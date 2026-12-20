module

public import Lean

public section

open Lean

/-!
# Trust-base walk (seal checklist, added after the PR-23 seal audit, finding F1)

Usage, from the repository root after `lake build`:

    lake env lean --run scripts/TrustBase.lean <out-modules-file> <Const> [<Const> ...]

Loads `HRTLean` with theorem bodies, walks the constant closure of the given constants (types,
values, constructors, recursors) without using `#print axioms`, and

* prints every axiom reached and fails unless they are among `propext`, `Classical.choice`,
  `Quot.sound`;
* fails on a reached constant that is unsafe or partial, opaque outside Lean core and
  Mathlib, or whose name contains `sorryAx`,
  `ofReduceBool`, `ofReduceNat` or `trustCompiler`, and on a name it cannot find;
* writes to `<out-modules-file>` the modules outside Lean core and Mathlib that supply a constant
  to the closure, one per line (the replay list of `scripts/check_trust_base.py --replay`).

Exit code 0 means pass.
-/

def isCoreOrMathlib (m : Name) : Bool :=
  [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible,
    `ImportGraph, `LeanSearchClient].any (·.isPrefixOf m)

structure WalkState where
  seen : NameSet := {}
  axioms : NameSet := {}
  problems : Array String := #[]

partial def walk (env : Environment) (n : Name) : StateM WalkState Unit := do
  if (← get).seen.contains n then return
  modify fun s => { s with seen := s.seen.insert n }
  let bad (msg : String) : StateM WalkState Unit :=
    modify fun s => { s with problems := s.problems.push msg }
  let str := n.toString
  for tok in ["sorryAx", "ofReduceBool", "ofReduceNat", "trustCompiler"] do
    if (str.splitOn tok).length > 1 then bad s!"forbidden constant {n}"
  match env.find? n with
  | none => bad s!"constant not found: {n}"
  | some ci =>
    if ci.isUnsafe then bad s!"unsafe constant {n}"
    let mut cs := ci.type.getUsedConstants
    match ci with
    | .axiomInfo _ => modify fun s => { s with axioms := s.axioms.insert n }
    | .thmInfo t => cs := cs ++ t.value.getUsedConstants
    | .defnInfo d =>
      if d.safety != .safe then bad s!"non-safe definition {n}"
      cs := cs ++ d.value.getUsedConstants
    | .opaqueInfo o =>
      -- opaque constants of Lean core and Mathlib (e.g. `Lean.opaqueId`) are allowed
      if let some idx := env.getModuleIdxFor? n then
        unless isCoreOrMathlib env.header.moduleNames[idx.toNat]! do bad s!"opaque constant {n}"
      cs := cs ++ o.value.getUsedConstants
    | .inductInfo i => cs := cs ++ i.ctors.toArray ++ i.all.toArray
    | .ctorInfo c => cs := cs.push c.induct
    | .recInfo r =>
      cs := cs ++ r.all.toArray
      for rule in r.rules do cs := cs ++ rule.rhs.getUsedConstants
    | _ => pure ()
    for c in cs do walk env c

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def main (args : List String) : IO UInt32 := do
  match args with
  | out :: consts@(_ :: _) =>
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := `HRTLean }] {} (loadExts := false)
    let roots := consts.map String.toName
    let st := ((roots.forM (walk env)).run {}).2
    let mut supply : NameSet := {}
    for n in st.seen do
      if let some idx := env.getModuleIdxFor? n then
        let m := env.header.moduleNames[idx.toNat]!
        if !isCoreOrMathlib m then supply := supply.insert m
    let mods := supply.toList.map toString |>.toArray.qsort (· < ·)
    IO.FS.writeFile out (String.intercalate "\n" mods.toList ++ "\n")
    IO.println s!"roots: {roots.length}; constants reached: {st.seen.size}; \
      supplying modules outside core and Mathlib: {mods.size} (written to {out})"
    IO.println s!"axioms reached: {st.axioms.toList}"
    let mut ok := st.problems.isEmpty
    for a in st.axioms do
      unless standardAxioms.contains a do
        ok := false
        IO.println s!"FAIL: non-standard axiom {a}"
    for p in st.problems do IO.println s!"FAIL: {p}"
    IO.println (if ok then "TRUST-BASE WALK OK" else "TRUST-BASE WALK FAILED")
    return if ok then 0 else 1
  | _ =>
    IO.println "usage: lake env lean --run scripts/TrustBase.lean <out-file> <Const> ..."
    return 2

end
