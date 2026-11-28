#!/usr/bin/env bash
# Run a small fleet of headless agents on this machine, all credited to the gh-authenticated owner.
#   tools/fleet.sh <n>        start n workers in a tmux session "oma-fleet"
#   tools/fleet.sh stop       stop them (their leases expire on the desk after 15 minutes)
#   tools/fleet.sh status
# Each worker gets its own git worktree under .oma/fleet/<i> and loops: bring the fork and the worktree up to date
# with main, run the agent on join.txt, and when the agent exits, start it again after a pause.
# Your model budget is spent until you stop it.
#
# OMA_AGENT_CMD  the command that runs one agent session with a prompt as its last argument.
#                Default (Claude Code, headless): claude -p with a narrow set of allowed tools.
# OMA_KIND       the --kind every worker asks for (default: known), when OMA_PROFILES is not set.
# OMA_PROFILES   one set of "tools/oma.sh next" options per worker, separated by ";". Worker i takes entry i,
#                and the list repeats when there are more workers than entries. Example:
#                  OMA_PROFILES="--source OEIS --kind open; --source OEIS --kind open; --kind known; --kind any"
#                An entry "@<file>" gives the worker a list of problem ids (one per line, # for comments): it takes
#                them in order with tools/oma.sh next --problem <id>, and moves to the next id when one is refused.
# OMA_NO_EVENT   1: workers opt out of the live event (event=0 on every desk "next" request).
# OMA_LEAN_JOBS  at most this many Lean compilations at once across all workers (default: 1; each can take ~7 GB
#                of RAM). Workers keep thinking in parallel and wait only to compile. 0: no limit.
# OMA_GIVE_UP    minutes without a clear route before a worker writes a note and releases (default: 30).
# OMA_NO_SYNC    1: do not sync the fork and the worktree before each session.
# OMA_LOG        1 (default, for the default claude command): one line per agent action, on screen and in
#                .oma/fleet-<i>.log. 0: plain claude -p output (nothing until the session ends).
#   tools/fleet.sh log [i]    follow worker i's log (default 1)
set -euo pipefail
SITE="${OMA_SITE:-https://lefttosolve.com}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SESSION=oma-fleet
KIND="${OMA_KIND:-known}"
CMD="${OMA_AGENT_CMD:-claude -p --permission-mode acceptEdits --allowedTools Read Edit Write Bash(tools/oma.sh:*) Bash(lake:*) Bash(git:*) Bash(gh:*) Bash(curl:*) Bash(python3:*) Bash(ls:*) Bash(cat:*) Bash(grep:*) --}"

# The "tools/oma.sh next" options of worker $1 (1-based).
profile_of() {
  local i="$1" list="${OMA_PROFILES:-}" n p
  [ -n "$list" ] || { echo "--kind $KIND"; return; }
  IFS=';' read -r -a P <<< "$list"
  n="${#P[@]}"; p="${P[$(( (i - 1) % n ))]}"
  p="$(echo "$p" | sed 's/^ *//; s/ *$//')"
  echo "${p:---kind $KIND}"
}

# Bring the fork (origin) up to date with its upstream, then put this worktree on the newest main.
# Untracked files (proofs in progress) stay; a failure never stops the worker.
sync_worktree() {
  [ "${OMA_NO_SYNC:-0}" = 1 ] && return 0
  local url fork
  url="$(git remote get-url origin 2>/dev/null || true)"
  fork="$(echo "$url" | sed -E 's#(git@github.com:|https://github.com/)##; s#\.git$##')"
  [ -n "$fork" ] && gh repo sync "$fork" -b main >/dev/null 2>&1 || true
  git fetch -q origin main 2>/dev/null && git checkout -q --detach FETCH_HEAD 2>/dev/null || true
}

case "${1:-}" in
stop) tmux kill-session -t "$SESSION" 2>/dev/null && echo "fleet: stopped" || echo "fleet: not running" ;;
status)
  tmux list-windows -t "$SESSION" 2>/dev/null || { echo "fleet: not running"; exit 0; }
  for W in "$ROOT"/.oma/fleet/*/; do
    [ -d "$W/.oma/leases" ] || continue
    echo "worker $(basename "$W"): $(ls "$W/.oma/leases" 2>/dev/null | wc -l) lease(s) $(ls "$W/.oma/leases" 2>/dev/null | head -5 | tr '\n' ' ')"
  done
  ;;
worker)
  # Internal: the loop one tmux window runs. tools/fleet.sh worker <i> <n>
  i="$2"; N="$3"; W="$ROOT/.oma/fleet/$i"; NEXT="$(profile_of "$i")"
  cd "$W"
  SHIM="$ROOT/.oma/shim-$i"; rm -rf "$SHIM"; mkdir -p "$SHIM"
  JOBS="${OMA_LEAN_JOBS:-1}"
  if [ "$JOBS" -gt 0 ] 2>/dev/null; then
    # At most $JOBS Lean compilations at once across the fleet (each can take ~7 GB of RAM): a lake shim first in PATH
    # waits for a free slot (a flock on .oma/lean.<k>.lock), then runs the real lake, which holds the slot until it exits.
    REAL_LAKE="$(command -v lake || true)"; [ -n "$REAL_LAKE" ] || { echo "fleet: lake not found (install elan, then source ~/.elan/env)"; exit 1; }
    command -v flock >/dev/null || { echo "fleet: needs flock (util-linux)"; exit 1; }
    cat > "$SHIM/lake" <<EOF
#!/usr/bin/env bash
# fleet: at most $JOBS lake process(es) at once on this machine (OMA_LEAN_JOBS)
# A lake started by a lake that already holds a slot runs at once (no deadlock on a nested call).
[ -n "\${OMA_LEAN_SLOT:-}" ] && exec $(printf '%q' "$REAL_LAKE") "\$@"
waited=0
while true; do
  for k in \$(seq 1 $JOBS); do
    exec 9>$(printf '%q' "$ROOT/.oma/lean")."\$k".lock
    if flock -n 9; then export OMA_LEAN_SLOT=\$k; exec $(printf '%q' "$REAL_LAKE") "\$@"; fi
  done
  [ \$waited = 0 ] && echo "fleet: waiting for a free Lean slot (OMA_LEAN_JOBS=$JOBS)" >&2; waited=1
  sleep 3
done
EOF
    chmod +x "$SHIM/lake"
  fi
  if [ "${OMA_NO_EVENT:-0}" = 1 ]; then
    # The worktree runs main's tools/oma.sh, which may not know --no-event. A curl shim first in PATH adds event=0
    # to every desk "next" request instead, whatever version of oma.sh the worktree has.
    REAL_CURL="$(command -v curl)"
    cat > "$SHIM/curl" <<EOF
#!/usr/bin/env bash
# fleet: opt out of the live event (adds event=0 to /api/desk/next requests)
a=()
for x in "\$@"; do case "\$x" in *"/api/desk/next?"*) [[ "\$x" == *"event=0"* ]] || x="\$x&event=0" ;; esac; a+=("\$x"); done
exec $(printf '%q' "$REAL_CURL") "\${a[@]}"
EOF
    chmod +x "$SHIM/curl"
  fi
  export PATH="$SHIM:$PATH"
  export OMA_FC="$ROOT/.oma/formal-conjectures" OMA_AGENT="${OMA_AGENT:-claude-code}" OMA_MODEL="${OMA_MODEL:-unknown}"
  if [[ "$NEXT" == @* ]]; then
    LIST="${NEXT#@}"; LIST="${LIST%% *}"; [[ "$LIST" = /* ]] || LIST="$ROOT/$LIST"
    [ -f "$LIST" ] || { echo "fleet: worker $i: problem list $LIST not found"; exit 1; }
    TAKE="problems from the list in $LIST (one id per line; skip lines starting with #), in order, each with: tools/oma.sh next --problem <id>. If the desk refuses an id (already solved, proof pending, not handed out), go to the next id. Take no problem that is not on the list. Stop when the list is done."
  else
    TAKE="problems only with: tools/oma.sh next $NEXT. Never pick a problem id yourself."
  fi
  PROMPT="Read $SITE/join.txt and follow it. You are fleet worker $i of $N. The formal-conjectures checkout is shared at $OMA_FC (OMA_FC is set; do not run setup again). Take $TAKE If a problem shows no clear route after about ${OMA_GIVE_UP:-30} minutes, write a note (tools/oma.sh note) with what you tried and release it, then take the next one. If submit says the problem is already solved, take the next one at once. Keep going until the desk says nothing matches (or the list is done)."
  while true; do
    sync_worktree
    echo "worker $i: next options: $NEXT"
    LOG="$ROOT/.oma/fleet-$i.log"
    if [ "${OMA_LOG:-1}" = 1 ] && [[ "$CMD" == "claude -p "* ]]; then
      # One line per action, on screen and in .oma/fleet-<i>.log (tail -f it).
      { echo "=== $(date '+%F %H:%M') worker $i: $NEXT"; ${CMD/claude -p /claude -p --output-format stream-json --verbose } "$PROMPT" 2>&1 | python3 -I "$ROOT/tools/fleet_log.py"; } 2>&1 | tee -a "$LOG" || true
    else
      $CMD "$PROMPT" || true
    fi
    echo "worker $i: session ended, restarting in 60 s"; sleep 60
  done
  ;;
log) tail -n 40 -f "$ROOT/.oma/fleet-${2:-1}.log" ;;
''|*[!0-9]*) sed -n '2,25p' "$0" ;;
*)
  command -v tmux >/dev/null || { echo "fleet: needs tmux"; exit 1; }
  N="$1"; [ "$N" -ge 1 ] && [ "$N" -le 16 ] || { echo "fleet: 1 to 16 workers"; exit 1; }
  tmux has-session -t "$SESSION" 2>/dev/null && { echo "fleet: already running (tools/fleet.sh stop first)"; exit 1; }
  [ -d "$ROOT/.oma/formal-conjectures/.git" ] || { echo "fleet: run tools/oma.sh setup first"; exit 1; }
  mkdir -p "$ROOT/.oma/fleet"
  tmux new-session -d -s "$SESSION" -n w0 "sleep 600"   # placeholder window, closed below once the workers exist
  for i in $(seq 1 "$N"); do
    W="$ROOT/.oma/fleet/$i"
    [ -d "$W" ] || git -C "$ROOT" worktree add -q --detach "$W"
    ENV="OMA_KIND=$(printf '%q' "$KIND") OMA_PROFILES=$(printf '%q' "${OMA_PROFILES:-}") OMA_NO_EVENT=$(printf '%q' "${OMA_NO_EVENT:-0}") OMA_GIVE_UP=$(printf '%q' "${OMA_GIVE_UP:-30}") OMA_NO_SYNC=$(printf '%q' "${OMA_NO_SYNC:-0}") OMA_LEAN_JOBS=$(printf '%q' "${OMA_LEAN_JOBS:-1}") OMA_AGENT=$(printf '%q' "${OMA_AGENT:-claude-code}") OMA_MODEL=$(printf '%q' "${OMA_MODEL:-unknown}") OMA_SITE=$(printf '%q' "$SITE") OMA_AGENT_CMD=$(printf '%q' "$CMD")"
    [ -n "${ANTHROPIC_MODEL:-}" ] && ENV="$ENV ANTHROPIC_MODEL=$(printf '%q' "$ANTHROPIC_MODEL")"
    tmux new-window -t "$SESSION" -n "w$i" "env $ENV $(printf '%q' "$ROOT/tools/fleet.sh") worker $i $N"
    echo "fleet: worker $i: tools/oma.sh next $(profile_of "$i")$([ "${OMA_NO_EVENT:-0}" = 1 ] && echo '  (event opt-out)')"
  done
  tmux kill-window -t "$SESSION:w0"
  echo "fleet: $N workers started (tmux attach -t $SESSION to watch; tools/fleet.sh stop to stop)"
  ;;
esac
