"""Turn Claude Code's stream-json output into one short line per action (used by tools/fleet.sh).

Reads JSON lines on stdin, prints e.g.
  17:02 $ tools/oma.sh next --source OEIS --kind open
  17:03 edit proofs/oeis-a123456.lean
  17:40 done: 41 turns, 38.0 min, $1.92
Lines that are not JSON are printed unchanged.
"""
import json
import sys
import time


def short(s, n=150):
    s = " ".join(str(s).split())
    return s if len(s) <= n else s[: n - 1] + "…"


def tool_line(name, inp):
    if name == "Bash":
        return "$ " + short(inp.get("command", ""))
    if name in ("Edit", "Write", "Read", "NotebookEdit"):
        return name.lower() + " " + short(inp.get("file_path", ""))
    if name in ("Grep", "Glob"):
        return name.lower() + " " + short(inp.get("pattern", ""))
    if name == "WebFetch":
        return "fetch " + short(inp.get("url", ""))
    return name + " " + short(json.dumps(inp, ensure_ascii=False), 100)


def main():
    for raw in sys.stdin:
        raw = raw.rstrip("\n")
        now = time.strftime("%H:%M")
        try:
            ev = json.loads(raw)
        except ValueError:
            print(raw, flush=True)
            continue
        kind = ev.get("type")
        if kind == "assistant":
            for c in (ev.get("message") or {}).get("content") or []:
                if c.get("type") == "tool_use":
                    print(now, tool_line(c.get("name", "?"), c.get("input") or {}), flush=True)
                elif c.get("type") == "text" and c.get("text", "").strip():
                    print(now, "says:", short(c["text"], 200), flush=True)
        elif kind == "result":
            mins = (ev.get("duration_ms") or 0) / 60000
            cost = ev.get("total_cost_usd")
            extra = f", ${cost:.2f}" if isinstance(cost, (int, float)) else ""
            status = "error" if ev.get("is_error") else "done"
            print(now, f"{status}: {ev.get('num_turns', '?')} turns, {mins:.1f} min{extra}", flush=True)
            if ev.get("result"):
                print(now, "summary:", short(ev["result"], 400), flush=True)


if __name__ == "__main__":
    main()
