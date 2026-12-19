# Seal audit: Proposition 4.1 and Theorem 4.7

- Manifest ids: `effExceptionalSet_subset_iUnion_closedEBall_v1`
  (`HRT.effExceptionalSet_subset_iUnion_closedEBall`, Prop 4.1) and
  `effExceptionalSet_cover_volume_of_sigmaSep_v1` (`HRT.effExceptionalSet_cover_volume_of_sigmaSep`,
  Thm 4.7). Seal commits: 8aebfaa (Prop 4.1, parent 29b50d1) and 38c3d71 (Thm 4.7, parent 8aebfaa).
- Auditor: independent reviewer agent (refute-first brief; did not see the prover's verdict). The
  auditor changed no file in the repository.
- Date: 2026-12-19.
- Verdict: **PASS** for both. No BLOCKER, HIGH or MEDIUM finding. The source nodes
  `prop:localization` and `thm:hrt-volume` are credited PROVED; `prop:localization#proj`
  PROVED_HELPER_BY_ROUTE (route PR-10); `sec4#packing` and `sec4#ballvol` PROVED_HELPER.

## Evidence the auditor checked

1. Seal diffs: in each frozen file only the line between the proof markers changed
   (Prop 4.1: `by exact HRT.Provider.effExceptionalSet_subset_iUnion_closedEBall hd f hf hm z hz`;
   Thm 4.7: `by exact HRT.Provider.effExceptionalSet_cover_volume_of_sigmaSep m hm c hc`, whose only
   explicit binders are `m hm c hc`, everything else sits under `∃ ε₀`). In the manifest only each
   anchor's `state` changed. No change under `HRTLean/Frozen/Defs/`, to other frozen files,
   `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` or `scripts/`. Prefix, suffix and
   `definition_closure` hashes recomputed with the auditor's own script: all match at the parent,
   at each seal and at HEAD. The graph `FROZEN_MANIFEST` pin equals the manifest sha256.
2. Guards: GUARD OK; `check_lean_modules` PASS (62 files); `check_duplicate_names` PASSED; graph
   linter `--check --require-all-reachable` exit 0.
3. Build: `lake build` succeeds (18571 jobs); the only warnings are the 6 `sorry` warnings of the
   remaining DRAFT anchors. The five touched modules were also recompiled from source with
   `lake env lean … -o`: exit 0, no output (control: the same command on `Thm33` prints its warning).
4. ABI: `compute_abi.py` reproduced all 36 manifest hashes (Prop 4.1 `f559f3a1…`, Thm 4.7
   `5df23209…`).
5. Axioms: an independent term walk (loads modules with `loadExts := false`, walks every constant's
   type and value, does not read stored axiom data) reports `SCANNED 28 BAD 0`: the 11 named
   theorems use only `propext`, `Classical.choice`, `Quot.sound`. Negative controls are flagged
   (`Thm33` for `sorryAx`; a scratch module with a custom axiom, an `unsafe def` and
   `native_decide`). Same result on oleans the auditor compiled. Static grep finds no sorry, admit,
   axiom, unsafe, implemented_by, extern, opaque, instance, set_option, macro, elab, attribute,
   `@[` or native_decide in the five files.
6. Kernel replay (`leanchecker -v`, per module, not `--fresh`) rc=0 for `Provider.Prop41`,
   `Frozen.Prop41`, `Infra.Packing`, `Provider.Thm47`, `Frozen.Thm47`, the 23 other project modules
   in the closure, and the auditor's freshly compiled oleans.
7. Statement fidelity: MATCH for both. Binder bins: Prop 4.1 SOURCE 9, TYPING 2, RULED 2 (`hd`: R2;
   `hm`: R9), EXCESS 0; Thm 4.7 SOURCE 14, TYPING 1, RULED 2 (`1 ≤ d`: R2; `FiniteDimensional`: R9),
   EXCESS 0. Quantifier order matches R11 (ε₀ before d and q; C after them, before f and V).
   - The approved draft texts are closed by the frozen exports; Thm 4.7 is also closed with
     `Real.rpow` and E_ε written out by hand; Prop 4.1 with λ_min written as an infimum over all
     eigenvalues and R_f as an explicit supremum (confirms `⟨m-1,_⟩` is the smallest eigenvalue).
   - Provider and frozen types: Thm 4.7 `Expr ==`; Prop 4.1 equal up to the auxiliary proof of
     `m - 1 < m` (definitionally equal; equal with proofs erased). No universe parameters.
   - `volume` on phase space is, by `rfl`, the additive Haar measure of the standard orthonormal
     basis (Lebesgue measure on Euclidean ℝ^{2d}); distance is Euclidean.
   - Four strictly stronger variants are rejected with a type mismatch: half the ball radius in
     Thm 4.7; C chosen before d and q; λ_max instead of λ_min in Prop 4.1; the σ hypothesis assumed
     only for δ ≤ 1/2.
   - Non-vacuity (compiled, no sorry): under linear independence `decayRadius < ⊤` for every
     0 ≤ ε < 1, so Prop 4.1 is not trivially true; its hypotheses are satisfiable at d = 1, m = 1;
     `sigmaSep f m δ ≤ 1` for d ≥ 1, so the Thm 4.7 hypothesis is a real inequality forcing c ≤ 1.
     Argued, not compiled: for the Gaussian with m = 1, σ ≥ (1 − e^{−π/2})δ², so q = 1.
8. Route fidelity: PR-10 describes the Prop 4.1 code (Cauchy–Schwarz ‖P_V x‖⁴ ≤ ‖c‖²‖b‖², the
   Rayleigh bound λ_min‖c‖² ≤ ‖P_V x‖², hence λ_min(1 − dist²) ≤ ‖b‖² with no G⁻¹; R_f enters only
   through its definition). Thm 4.7 follows the source route (ε₀ = √(c/(2(m+1))),
   δ = (ε/ε₀)^{1/q} ≤ 1, Lemma 2.2 rules out m+1 δ-separated points, a maximal separated subset
   has at most m points and its closed δ-balls cover E_ε, C = m·|B(0,1)|·ε₀^{−2d/q}, as at line 1040).
   Thm 4.7 consumes the sealed Lemma 2.2 export `HRT.gramEig_le_sum_infDist_sq`; Prop 4.1 consumes
   the sealed `HRT.gramEig_spec`.

| `name` | module | source lines | MATCH or DIFF | axioms | result |
|---|---|---|---|---|---|
| `HRT.effExceptionalSet_subset_iUnion_closedEBall` | HRTLean.Frozen.Prop41 | 831–842 | MATCH (R2, R8, R9) | standard | PASS: PROVED |
| `HRT.Provider.effExceptionalSet_subset_iUnion_closedEBall` | HRTLean.Provider.Prop41 | 844–858 | MATCH type (up to aux proof constant); route PR-10 | standard | PASS |
| `HRT.Provider.gramEig_last_mul_le` | HRTLean.Provider.Prop41 | 850 (Rayleigh, PR-10) | helper | standard | PASS as helper |
| `HRT.Provider.gramEig_last_mul_sub_infDist_sq_le` | HRTLean.Provider.Prop41 | 845–851 | DIFF (route PR-10, no G⁻¹) | standard | PASS as helper |
| `HRT.effExceptionalSet_cover_volume_of_sigmaSep` | HRTLean.Frozen.Thm47 | 1028–1037 | MATCH (R2, R8, R9, R11) | standard | PASS: PROVED |
| `HRT.Provider.effExceptionalSet_cover_volume_of_sigmaSep` | HRTLean.Provider.Thm47 | 1039–1041 (→ 952–958) | MATCH (`Expr ==`) | standard | PASS |
| `HRT.Provider.card_le_of_sigmaSep` | HRTLean.Provider.Thm47 | 955, 1040 | helper | standard | PASS as helper |
| `HRT.exists_finset_cover_of_separated_card_le` | HRTLean.Infra.Packing | 957, 1021, 1161 | helper | standard | PASS as helper |
| `HRT.exists_injective_fin_of_le_card` | HRTLean.Infra.Packing | 955 | helper | standard | PASS as helper |
| `HRT.finrank_phase` | HRTLean.Infra.Packing | §1.3 | helper | standard | PASS as helper |
| `HRT.volume_biUnion_closedBall_le` | HRTLean.Infra.Packing | 957, 1161–1164 | helper | standard | PASS as helper |

"standard" means `propext`, `Classical.choice` and `Quot.sound`, as found by the independent
constant walk.

## Findings and resolutions

1. LOW (process). PR-10 replaces the printed G⁻¹ argument without an author ruling. The skill's
   errata reference asks for an author ruling on every proof-route change that replaces a printed
   argument; this project's ledger says ROUTE rows need none, and PR-1 to PR-9 were handled the same
   way (earlier audits recorded INFO). The sealed statement is unaffected. **Open:** one author
   ruling covering all ROUTE rows (PR-1 to PR-10 and later) will be requested from the author.
2. LOW (predates these seals, since 14bfec3). The `definition_closure` of every Phase 2 anchor omits
   `HRTLean/Frozen/Defs/Character.lean`, although both statements reach `HRT.character` through
   `tfShift → modulation → character` via the non-frozen `HRTLean.Infra.Character`. Still protected:
   `character_v1` has its own manifest entry and the guard enforces its whole-file hash. **Open
   process item** (already listed for the Phase 1 modulation body): add the closure entry at the next
   manifest version bump; changing closures of sealed anchors now would itself be a frozen change.
3. INFO. The Prop 4.1 provider does not use `hz` (linear independence) or `hd`. If the shifts are
   dependent, λ_min = 0 and R_f(0) = ⊤, so the conclusion is trivial; under the source premise it has
   content. Recorded in PR-10. No change.
4. INFO. The Thm 4.7 provider does not use `‖f‖ = 1` or `1 ≤ d` (the §4 standing assumption; the
   theorem also holds at d = 0). Now noted in the `thm:hrt-volume` LEAN_NOTE. No other change.
5. INFO (graph wording). `lem:chi.3` (REPLACED_BY_ROUTE) had `LEAN_REF` naming the `eq:modulus`
   lemma. **Fixed:** `LEAN_REF: -`, and the LEAN_NOTE names the lemma the route uses. The EDGE list
   of `prop:localization` (to `lem:chi.3`, and to `sec4#Rf` "definition and finiteness") records the
   source proof's topology and stays; its LEAN_NOTE now says the Lean route is narrower.
6. INFO (style). Four lines over 100 characters (Provider/Prop41.lean 123 and 127, Provider/Thm47.lean
   87, Infra/Packing.lean 34). **Fixed** by line breaks only; rebuilt, guards, `#print axioms` and
   `leanchecker` on the five modules re-run clean.
7. INFO. Provider/Prop41 imports two helpers from `Provider/Lemma22` and unfolds the literal body of
   the audited definition `gramEig`. Legitimate. No change.
8. INFO (tooling). The skill's `stmt_check.py` was not run (its driver does not compile on
   Lean 4.37.1); the auditor relied on byte-identical prefix, suffix and closure hashes, exact-type
   checks, expression comparisons and the four negative controls. No fresh-clone rebuild; the five
   modules were recompiled from source and re-scanned. Open item as before: port the driver.
9. INFO. README rows still said "seal audit pending". **Fixed:** both now read
   `PROVED (sealed, independent seal audit PASS)`.

```
DRAFT_ANCHORS: 6 (Thm33, Prop46, Prop48, Cor49Ineq, Cor49Card, Thm410)
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0 (guard OK)
SEALED_AND_AUDITED: 2 (HRT.effExceptionalSet_subset_iUnion_closedEBall,
  HRT.effExceptionalSet_cover_volume_of_sigmaSep)
```
