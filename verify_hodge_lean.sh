#!/usr/bin/env bash
set -euo pipefail

TARGETS=("$@")
if [ ${#TARGETS[@]} -eq 0 ]; then
  mapfile -t TARGETS < <(LC_ALL=C find Hodge -maxdepth 1 -name '*.lean' | sort)
fi

if [ ${#TARGETS[@]} -eq 0 ]; then
  echo "ERROR: No Lean target files found." >&2
  exit 1
fi

echo "=== Gate 1: Forbidden-keyword scan (comment-stripped) ==="
python3 - "${TARGETS[@]}" <<'PY'
import pathlib, re, sys

def strip_lean_comments(src: str) -> str:
    out = []
    i, n = 0, len(src)
    block_depth = 0
    in_str = False
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if c == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif c == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            else:
                if c == '"':
                    in_str = False
                i += 1
        else:
            if c == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif c == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif c == '"':
                in_str = True
                out.append(c)
                i += 1
            else:
                out.append(c)
                i += 1
    return "".join(out)

FORBIDDEN_RE = re.compile(
    r"\b(?:sorry|admit|sorryAx|native_decide|bv_decide|ofReduceBool|trustCompiler|unsafe|partial|implemented_by)\b"
    r"|^\s*(?:private\s+|protected\s+)?axiom\b"
    r"|_native\.",
    re.MULTILINE,
)

bad = False
for path_str in sys.argv[1:]:
    p = pathlib.Path(path_str)
    if not p.is_file():
        print(f"ERROR: Missing {path_str}", file=sys.stderr)
        sys.exit(1)
    code = strip_lean_comments(p.read_text(encoding="utf-8"))
    for m in FORBIDDEN_RE.finditer(code):
        line_no = code[: m.start()].count("\n") + 1
        print(f"FAIL: Forbidden token {m.group(0)!r} in {path_str}:{line_no}", file=sys.stderr)
        bad = True
if bad:
    sys.exit(1)
print(f"  [OK] {len(sys.argv) - 1} file(s) free of forbidden keywords in code.")
PY

echo "=== Gate 2: Compile & strict #print axioms allowlist ==="
TOTAL_THMS=0
for f in "${TARGETS[@]}"; do
  OUT="$(lake env lean -DwarningAsError=true "$f" 2>&1)"
  COUNT="$(python3 - "$f" "$OUT" <<'PY'
import re, sys

fname = sys.argv[1]
text = sys.argv[2]

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_RE = re.compile(r"(?:sorryAx|ofReduceBool|trustCompiler|native_decide|bv_decide|unsafe|partial|implemented_by|_native\.|\.ax_)")

# Normalize multiline `#print axioms` lists.
norm = []
buf = ""
in_br = False
for raw in text.splitlines():
    s = re.sub(r"^(?:info|warning|error):\s*[^:]+:\d+:\d+:\s*", "", raw.strip())
    if not in_br:
        if "depends on axioms:" in s and "[" in s and "]" not in s:
            buf = s
            in_br = True
        else:
            norm.append(s)
    else:
        buf += " " + s
        if "]" in s:
            norm.append(buf)
            buf = ""
            in_br = False
if buf:
    norm.append(buf)

dep_re = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[(.*?)\]\s*$")
none_re = re.compile(r"^'([^']+)'\s+does not depend on any axioms\s*$")

reports = []
for line in norm:
    m = dep_re.match(line)
    if m:
        raw_list = m.group(2).strip()
        axs = [a.strip() for a in raw_list.split(",") if a.strip()] if raw_list else []
        reports.append((m.group(1).strip(), axs))
        continue
    m0 = none_re.match(line)
    if m0:
        reports.append((m0.group(1).strip(), []))

if not reports:
    print(f"FAIL: No `#print axioms` reports found in {fname} (fail-closed).", file=sys.stderr)
    sys.exit(1)

errors = []
for thm, axs in reports:
    disallowed = [a for a in axs if a not in ALLOWED or FORBIDDEN_RE.search(a)]
    if disallowed:
        errors.append(f"{thm}: disallowed axioms {disallowed}")

if errors:
    print(f"FAIL: Axiom allowlist violated in {fname}:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    sys.exit(1)

print(len(reports))
PY
)"
  echo "  [OK] $f (${COUNT} theorem axiom report(s) strictly in {propext, Classical.choice, Quot.sound})"
  TOTAL_THMS=$((TOTAL_THMS + COUNT))
done

echo "ALL GATES PASSED (${#TARGETS[@]} files, ${TOTAL_THMS} #print axioms reports verified)."
