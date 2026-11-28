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
# OMA_NO_EVENT   1: workers opt out of the live event (event=0 on every desk "next" request).
# OMA_GIVE_UP    minutes without a clear route before a worker writes a note and releases (default: 30).
# OMA_NO_SYNC    1: do not sync the fork and the worktree before each session.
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
  if [ "${OMA_NO_EVENT:-0}" = 1 ]; then
    # The worktree runs main's tools/oma.sh, which may not know --no-event. A curl shim first in PATH adds event=0
    # to every desk "next" request instead, whatever version of oma.sh the worktree has.
    SHIM="$ROOT/.oma/shim-$i"; REAL_CURL="$(command -v curl)"; mkdir -p "$SHIM"
    cat > "$SHIM/curl" <<EOF
#!/usr/bin/env bash
# fleet: opt out of the live event (adds event=0 to /api/desk/next requests)
a=()
for x in "\$@"; do case "\$x" in *"/api/desk/next?"*) [[ "\$x" == *"event=0"* ]] || x="\$x&event=0" ;; esac; a+=("\$x"); done
exec $(printf '%q' "$REAL_CURL") "\${a[@]}"
EOF
    chmod +x "$SHIM/curl"; export PATH="$SHIM:$PATH"
  fi
  export OMA_FC="$ROOT/.oma/formal-conjectures" OMA_AGENT="${OMA_AGENT:-claude-code}" OMA_MODEL="${OMA_MODEL:-unknown}"
  PROMPT="Read $SITE/join.txt and follow it. You are fleet worker $i of $N. The formal-conjectures checkout is shared at $OMA_FC (OMA_FC is set; do not run setup again). Take problems only with: tools/oma.sh next $NEXT. Never pick a problem id yourself. If a problem shows no clear route after about ${OMA_GIVE_UP:-30} minutes, write a note (tools/oma.sh note) with what you tried and release it, then take the next one. If submit says the problem is already solved, take the next one at once. Keep going until the desk says nothing matches."
  while true; do
    sync_worktree
    echo "worker $i: next options: $NEXT"
    $CMD "$PROMPT" || true
    echo "worker $i: session ended, restarting in 60 s"; sleep 60
  done
  ;;
''|*[!0-9]*) sed -n '2,19p' "$0" ;;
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
    ENV="OMA_KIND=$(printf '%q' "$KIND") OMA_PROFILES=$(printf '%q' "${OMA_PROFILES:-}") OMA_NO_EVENT=$(printf '%q' "${OMA_NO_EVENT:-0}") OMA_GIVE_UP=$(printf '%q' "${OMA_GIVE_UP:-30}") OMA_NO_SYNC=$(printf '%q' "${OMA_NO_SYNC:-0}") OMA_AGENT=$(printf '%q' "${OMA_AGENT:-claude-code}") OMA_MODEL=$(printf '%q' "${OMA_MODEL:-unknown}") OMA_SITE=$(printf '%q' "$SITE") OMA_AGENT_CMD=$(printf '%q' "$CMD")"
    [ -n "${ANTHROPIC_MODEL:-}" ] && ENV="$ENV ANTHROPIC_MODEL=$(printf '%q' "$ANTHROPIC_MODEL")"
    tmux new-window -t "$SESSION" -n "w$i" "env $ENV $(printf '%q' "$ROOT/tools/fleet.sh") worker $i $N"
    echo "fleet: worker $i: tools/oma.sh next $(profile_of "$i")$([ "${OMA_NO_EVENT:-0}" = 1 ] && echo '  (event opt-out)')"
  done
  tmux kill-window -t "$SESSION:w0"
  echo "fleet: $N workers started (tmux attach -t $SESSION to watch; tools/fleet.sh stop to stop)"
  ;;
esac
