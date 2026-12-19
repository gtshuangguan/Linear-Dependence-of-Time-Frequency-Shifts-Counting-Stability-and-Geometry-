# Seal audit: Proposition 4.6

- Manifest id: `tfae_linearIndependent_sigmaSep_cover_v1`
  (`HRT.tfae_linearIndependent_sigmaSep_cover`). Seal commit: 149ac38 (parent 7ff19c8).
- Auditor: independent reviewer agent (refute-first brief; did not see the prover's verdict). It
  worked in a separate worktree at 149ac38 that shared only `.lake/packages`, and changed no file in
  the repository.
- Date: 2026-12-19.
- Verdict: **PASS**. No BLOCKER, HIGH or MEDIUM finding. The source node `prop:hrt-equiv` is credited
  PROVED through the Lean route `prop:hrt-equiv#riesz` (PR-11), credited PROVED_HELPER_BY_ROUTE.

## Evidence the auditor checked

1. Seal diff: the frozen proof body is exactly
   `by exact HRT.Provider.tfae_linearIndependent_sigmaSep_cover hd f hf hm` (explicit binders in
   order); in the manifest only this anchor's `state` changed (DRAFT_SORRY → SEALED). No change under
   `HRTLean/Frozen/Defs/`, to other frozen files, `lakefile.toml`, `lake-manifest.json`,
   `lean-toolchain` or `scripts/`. Prefix (`db5c2e95…f351`), suffix (`0c7ddba2…9df9`), full-file and
   `definition_closure` hashes of all 36 anchors recomputed from git blobs at parent and seal:
   0 mismatches. The graph pin equals the manifest sha256 (`8942d1ba…dbf`). The frozen statement is
   identical to the approved draft.
2. Guards: GUARD OK; `check_lean_modules` PASS (62 files); `check_duplicate_names` PASSED; graph
   linter exit 0.
3. Build in the worktree: `lake build` exit 0 (18571 jobs, all 62 project modules compiled from
   source); the only warnings are the five DRAFT anchors' `sorry` warnings.
4. ABI: `compute_abi.py` 36/36 (Prop 4.6 `29d94e3d…ed4b`).
5. Axioms: independent term walk (`loadExts := false`, walks every type and value, no stored axiom
   data). Negative controls flagged: custom axiom, `sorry`, `unsafe def`, `partial def`,
   `native_decide` (clean control passes). Prop 4.6 closure: the export, the provider, 11 helpers and
   9 auxiliaries use only `propext`, `Classical.choice`, `Quot.sound`. Whole project: 339 constants,
   exactly the five DRAFT anchors flagged (via `sorryAx`). Static grep of the provider and frozen file
   for forbidden constructs: none.
6. Kernel replay (`leanchecker -v`, per module, not `--fresh`): rc=0 on all 26 project modules in
   the import closure of `Frozen.Prop46`; no DRAFT module is in that closure.
7. Statement fidelity: MATCH under R2, R7, R8, R9. Binder bins: SOURCE 4 (`f`, `hf`, `m`, `hm`),
   TYPING 1 (`d`), RULED 1 (`hd`, R2), EXCESS 0. Items (1)–(3) match L1007–L1009 with the order
   δ → ε → V; `sigmaSep` and `effExceptionalSet` match the source definitions; provider and frozen
   types are alpha-equal (binder name `_hf` only).
   - Exact probes: the statement with σ_f, E_ε and the balls unfolded by hand, and the TFAE written as
     three equivalences, are closed by the export; `Fin.last m` is the smallest eigenvalue.
   - Negative controls (9/9 rejected): m − 1 balls; open balls; σ at m + 1; ε chosen before δ;
     (1) without distinctness; (2) weakened to 0 ≤ σ; dimension ≤ m + 1; radius δ/2; (1) with m + 2
     points.
   - Non-vacuity (compiled): hypotheses jointly satisfiable (d = 1, m = 1); σ_f(m,δ) < ⊤ for d ≥ 1;
     (1) holds at m = 1 for every nonzero f, so σ_f(1,δ) > 0 and the m = 1 cover follow through the
     export; E_ε(f,⊥) is everything once ε ≥ ‖f‖, so ε in (3) is a real constraint.
8. Route fidelity: every step of the (1) ⇒ (2) route checked (Riesz bound at a unit eigenvector
   bounds λ_{m+1}; split estimate `(η − nε)`; gap lemma by pigeonhole; translation by the
   composition law with unimodular phases; decay of V_f f from Lemma 2.1(4); far points pass (1) to
   smaller sets; compactness for bounded configurations; no circularity in the strong induction).
   (2) ⇒ (3) and (3) ⇒ (1) follow the source; (2) ⇒ (3) consumes the sealed Lemma 2.2 export. PR-11
   and the graph LEAN_NOTE are accurate.

| `name` | module | source lines | MATCH or DIFF | axioms | result |
|---|---|---|---|---|---|
| `HRT.tfae_linearIndependent_sigmaSep_cover` | HRTLean.Frozen.Prop46 | 1004–1011 (σ: 999–1002) | MATCH (R2, R7, R8, R9) | standard | PASS: PROVED |
| `HRT.Provider.tfae_linearIndependent_sigmaSep_cover` | HRTLean.Provider.Prop46 | 1014–1024 | MATCH type (alpha-equal); route PR-11 | standard | PASS |
| `HRT.Provider.le_gramEig_last_of_riesz` | HRTLean.Provider.Prop46 | 1015 (PR-11) | helper | standard | PASS as helper |
| `HRT.Provider.norm_inner_sum_sum_le` | HRTLean.Provider.Prop46 | 994 | helper | standard | PASS as helper |
| `HRT.Provider.riesz_of_split` | HRTLean.Provider.Prop46 | 990–996 | helper | standard | PASS as helper |
| `HRT.Provider.exists_pos_forall_mem` | HRTLean.Provider.Prop46 | – | helper | standard | PASS as helper |
| `HRT.Provider.exists_gap` | HRTLean.Provider.Prop46 | 985–989 | helper | standard | PASS as helper |
| `HRT.Provider.exists_norm_sum_tfShift_sub` | HRTLean.Provider.Prop46 | 992; 262–282 | helper | standard | PASS as helper |
| `HRT.Provider.exists_norm_inner_tfShift_le` | HRTLean.Provider.Prop46 | 300, 994 | helper | standard | PASS as helper |
| `HRT.Provider.eq_zero_of_sum_tfShift_eq_zero` | HRTLean.Provider.Prop46 | 1015 | helper | standard | PASS as helper |
| `HRT.Provider.exists_riesz_bounded` | HRTLean.Provider.Prop46 | 992 | helper | standard | PASS as helper |
| `HRT.Provider.exists_riesz` | HRTLean.Provider.Prop46 | 1015 (replaces 975–997) | helper | standard | PASS as helper |
| `HRT.Provider.exists_pos_le_dist` | HRTLean.Provider.Prop46 | 1023 | helper | standard | PASS as helper |

"standard" means `propext`, `Classical.choice` and `Quot.sound`, as found by the independent
constant walk. Consumed from earlier audits: `HRT.Provider.card_le_of_sigmaSep`,
`HRT.exists_finset_cover_of_separated_card_le` and the sealed Lemma 2.2 export.

## Findings and resolutions

1. LOW. `prop:hrt-equiv` was credited PROVED while its DEPS still listed `lem:blocks` (NOT_STARTED,
   depending on the EXTERNAL `ext:eig-continuity`), against the letter of EXTERNAL_POLICY.
   **Fixed:** the (1) ⇒ (2) step is now two `KIND: route` nodes on `prop:hrt-equiv`:
   `prop:hrt-equiv#blocks` (source route, DEPS `lem:blocks`, NOT_STARTED, unused) and
   `prop:hrt-equiv#riesz` (Lean route PR-11, DEPS `lem:chi.4`, `sec2.1#weyl`,
   `ext:strong-continuity`, `eq:modulus`, PROVED_HELPER_BY_ROUTE). DEPS of `prop:hrt-equiv` are now
   `lem:kyfan`, `sec4#packing`. Linter exit 0; dashboard regenerated.
2. LOW. The PR-11 ledger row lacked the "Reason and cost" cell. **Fixed:** the cell now states the
   gain (no compactness, subsequences or eigenvalue continuity) and the cost (Lemma 4.5 is still owed
   by Prop 4.8). Unescaped `|` inside code spans in rows PR-4 to PR-6 (older) also escaped.
3. LOW. README said Lemma 4.5 is proved inside Props 4.6 and 4.8. **Fixed.**
4. LOW (process). PR-11 replaces a printed argument without an author ruling. **Open:** included in
   the single author-ruling request covering all ROUTE rows (PR-1 to PR-11).
5. LOW (older, open). Phase 2 `definition_closure` entries omit `Frozen/Defs/Character.lean`
   (protected by its own `character_v1` hash). Unchanged.
6. INFO. `‖f‖ = 1` is unused (disclosed in PR-11); `hm` is used only in an auxiliary proof term
   (the TFAE also holds at m = 0); `hd` is needed (far points need a nontrivial phase space). No
   change.
7. INFO (style). Unused `[DecidableEq ι]` binders on `exists_riesz_bounded` and
   `exists_pos_le_dist`. **Fixed** (binders removed, `classical` inside the proofs); rebuilt, guards,
   `#print axioms` and `leanchecker` re-run clean. The frozen statement and ABI are unaffected.
8. INFO. The provider creates a private equation lemma `HRT.stft.eq_1` (standard axioms). No change.
9. INFO (tooling). `stmt_check.py` not run (driver does not compile on 4.37.1); no fresh clone, but
   the worktree compiled all project modules from source.

```
DRAFT_ANCHORS: 5 (Thm33, Prop48, Cor49Ineq, Cor49Card, Thm410)
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_AND_AUDITED: 1 (HRT.tfae_linearIndependent_sigmaSep_cover)
```
