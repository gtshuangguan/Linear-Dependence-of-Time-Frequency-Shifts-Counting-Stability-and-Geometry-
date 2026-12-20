#!/usr/bin/env python3
"""Trust-base check for sealed exports (added after the PR-23 seal audit, finding F1).

Run from the repository root after `lake build`:

    python3 scripts/check_trust_base.py [--replay]

1. Token scan: every `*.lean` file under `HRTLean/` and `vendor/` (comments removed) must not
   contain native_decide, `set_option debug.`, implemented_by, @[extern], `unsafe`,
   ofReduceBool, ofReduceNat or trustCompiler. (`sorry` and `axiom` are covered by
   check_frozen_anchors.py, which scans the same files.)
2. Closure walk: `scripts/TrustBase.lean` walks the constant closure of every manifest export
   and fails on any axiom other than propext, Classical.choice, Quot.sound, and on unsafe,
   partial, opaque or sorry-like constants. It writes the modules outside Lean core and Mathlib
   that supply constants to `.lake/trust-base-modules.txt`.
3. With --replay: `lake env leanchecker` (never --fresh) on each of those modules, one at a time.
   Mathlib and core are not replayed (as in every seal audit of this project).

Exit code 0 means pass.
"""

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(".").resolve()
TOKENS = [
    r"\bnative_decide\b",
    r"set_option\s+debug\.",
    r"\bimplemented_by\b",
    r"@\[\s*extern\b",
    r"\bunsafe\b",
    r"\bofReduceBool\b",
    r"\bofReduceNat\b",
    r"\btrustCompiler\b",
]
EXTRA_ROOTS = ["HRT.Loj.lojasiewiczGradientInequality"]
MODULES_OUT = ROOT / ".lake" / "trust-base-modules.txt"


def strip_comments(text: str) -> str:
    """Remove Lean line comments and (nested) block comments; keep line breaks."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def token_scan() -> bool:
    ok, count = True, 0
    for base in ("HRTLean", "vendor"):
        for path in sorted((ROOT / base).rglob("*.lean")):
            count += 1
            lines = strip_comments(path.read_text(encoding="utf-8")).split("\n")
            for lineno, line in enumerate(lines, 1):
                for tok in TOKENS:
                    if re.search(tok, line):
                        ok = False
                        print(f"FAIL token {tok!r}: {path.relative_to(ROOT)}:{lineno}")
    print(f"token scan: {count} files, {'OK' if ok else 'FAILED'}")
    return ok


def closure_walk() -> bool:
    manifest = json.loads((ROOT / "manifest" / "frozen-anchors.json").read_text())
    anchors = manifest["anchors"] if isinstance(manifest, dict) else manifest
    exports = [a["export"] for a in anchors] + EXTRA_ROOTS
    cmd = ["lake", "env", "lean", "--run", "scripts/TrustBase.lean", str(MODULES_OUT)] + exports
    res = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    print(res.stdout.rstrip())
    if res.returncode != 0:
        print(res.stderr.rstrip()[-2000:])
    return res.returncode == 0


def replay() -> bool:
    mods = [m for m in MODULES_OUT.read_text().split() if m]
    failed = []
    for i, mod in enumerate(mods, 1):
        res = subprocess.run(["lake", "env", "leanchecker", mod], cwd=ROOT,
                             capture_output=True, text=True)
        if res.returncode != 0:
            failed.append(mod)
            print(f"FAIL replay {mod} (rc={res.returncode}) {res.stderr.strip()[-300:]}")
        if i % 25 == 0:
            print(f"  replayed {i}/{len(mods)}")
    print(f"replay: {len(mods) - len(failed)}/{len(mods)} modules pass")
    return not failed


def main() -> int:
    ok = token_scan()
    ok = closure_walk() and ok
    if "--replay" in sys.argv[1:]:
        ok = replay() and ok
    print("TRUST-BASE CHECK OK" if ok else "TRUST-BASE CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
