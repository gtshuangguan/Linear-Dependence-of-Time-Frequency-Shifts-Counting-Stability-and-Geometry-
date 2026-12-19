#!/usr/bin/env python3
"""Print the ABI hash of each frozen export.

ABI hash := sha256 of the constant's elaborated type, pretty-printed with
pp.all, pp.proofs, pp.deepTerms and unlimited pp.maxSteps (so nothing is elided).
Run from the repository root after `lake build`.
"""
import hashlib, json, subprocess, sys, tempfile, pathlib, os

def abi_hashes(names, imports):
    src = "\n".join(f"import {m}" for m in imports) + "\n"
    src += ("set_option pp.all true in\nset_option pp.maxSteps 100000000 in\n"
            "set_option pp.deepTerms true in\nset_option pp.proofs true in\n"
            "open Lean Meta in\nrun_meta do\n  for n in [" + ", ".join("`" + n for n in names) + "] do\n"
            "    let c ← getConstInfo n\n    let t ← ppExpr c.type\n"
            "    IO.println s!\"ABI|{n}|{toString t |>.replace \"\\n\" \" \"}\"\n")
    with tempfile.TemporaryDirectory() as tmp:
        f = pathlib.Path(tmp) / "Abi.lean"
        f.write_text(src)
        out = subprocess.run(["lake", "env", "lean", str(f)], capture_output=True, text=True).stdout
    result = {}
    for line in out.splitlines():
        if line.startswith("ABI|"):
            _, name, text = line.split("|", 2)
            result[name] = hashlib.sha256(text.encode()).hexdigest()
    missing = set(names) - set(result)
    if missing:
        sys.exit(f"ABI probe failed for: {sorted(missing)}")
    return result

if __name__ == "__main__":
    manifest = json.load(open(sys.argv[1]))
    names = [a["export"] for a in manifest["anchors"]]
    imports = sorted({a["path"][:-5].replace("/", ".") for a in manifest["anchors"]})
    for n, h in abi_hashes(names, imports).items():
        print(n, h)
