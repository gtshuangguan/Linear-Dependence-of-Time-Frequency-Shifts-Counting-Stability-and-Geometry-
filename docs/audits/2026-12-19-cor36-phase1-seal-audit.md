# Seal audit: Corollary 3.6 and Phase 1 closure

- Manifest id: `dependentTuples_isClosed_measure_zero_v1` (`HRT.dependentTuples_isClosed_measure_zero`).
  Seal commit: 67ee079 (parent 1fb980f).
- Auditor: independent reviewer agent (refute-first brief; did not see the prover's verdict).
- Date: 2026-12-19.
- Verdict: **PASS**. The source node `cor:ae` is credited PROVED, and Phase 1 is closed.

## Evidence the auditor checked

1. Seal diff: in `HRTLean/Frozen/Cor36.lean` only the proof body changed
   (`by sorry` → `by exact HRT.Provider.dependentTuples_isClosed_measure_zero hd f hf hN`, explicit
   binders in order; prefix and suffix bytes identical); in the manifest only this anchor's
   `state`. No change to `Frozen/Defs`, other frozen files, `Infra/*`, the other providers,
   `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `scripts/`, `source/`,
   `docs/approvals`. Since the freeze commit bea2169 the `HRTLean/Frozen` tree changed only in the
   five proof bodies, and every manifest field except `state` is unchanged. All closure, file,
   prefix and suffix hashes recomputed: 0 mismatches.
2. Guards: GUARD OK; `check_lean_modules` PASS (32 files); `check_duplicate_names` PASSED; graph
   linter exit 0; FROZEN_MANIFEST pin equals the manifest sha256.
3. ABI: all 19 manifest hashes reproduced; graph anchor nodes agree with the manifest.
4. Axioms: `propext`, `Classical.choice`, `Quot.sound` only, for all six frozen theorem exports,
   the Cor 3.6 provider and helpers, and `HRT.Provider.finite_exceptionalSet`. No `sorry`,
   `admit`, `axiom`, `opaque`, `implemented_by`, `extern`, `unsafe`, `set_option`, macros,
   notation, `native_decide` or public instances anywhere in `HRTLean/`.
5. Kernel replay (`leanchecker`, per module) exit 0 for all 31 library modules.
6. Statement fidelity: MATCH against source L595–L601 (three conjuncts, `N ≥ 1`, `f ≠ 0`, `d ≥ 1`
   per D-2). `volume` on `Phase d` is an additive Haar measure (`measureSpaceOfInnerProductSpace`),
   carried by `WithLp.volume_preserving_ofLp` / `PiLp.volume_preserving_ofLp` to Lebesgue measure,
   and `volume` on `Fin N → Phase d` is `Measure.pi`. Non-vacuity: the tuple space has nonzero
   measure, the a.e. conjunct yields an independent tuple, a nonzero `f` exists; repeated points are
   dependent and `D_1(f) = ∅`, as in the paper. Provider type `==` and defeq to the frozen type.
7. Route fidelity: PR-8 describes the code and is sound; node `cor:ae` is truthful; all 36 `HRT.*`
   names cited in the graph exist.
8. Phase 1 closure: 19/19 anchors SEALED; the five roots `prop:indep`, `thm:count`, `cor:ae`,
   `cor:rank`, `prop:superadd` are PROVED; no node in any root closure is NOT_STARTED; both external
   nodes have Lean proofs; `thm:count#translate` and `prop:indep#expsum` are replaced by recorded
   routes; the only PARTIAL node, `sec2.1#weyl`, lacks only the Weyl-shift ρ relation, which no
   Phase 1 proof uses.

| `name` | module | source lines | MATCH or DIFF | axioms | result |
|---|---|---|---|---|---|
| `HRT.dependentTuples_isClosed_measure_zero` | HRTLean.Frozen.Cor36 | 595–601 (proof 603–617) | MATCH (D-2) | standard | PASS: PROVED |
| `HRT.Provider.dependentTuples_isClosed_measure_zero` | HRTLean.Provider.Cor36 | 595–617 | MATCH (type identical) | standard | PASS |
| `HRT.Provider.isClosed_dependentTuples` | HRTLean.Provider.Cor36 | 604 | route PR-8 | standard | PASS as helper |
| `HRT.Provider.tfShift_cons` | HRTLean.Provider.Cor36 | bookkeeping for 612 | helper | standard | PASS as helper |
| `HRT.Provider.slice_subset_exceptionalSet` | HRTLean.Provider.Cor36 | 612 | MATCH (inclusion used) | standard | PASS as helper |
| `HRT.Provider.volume_dependentTuples` | HRTLean.Provider.Cor36 | 606–616 | route PR-8 | standard | PASS as helper |
| `HRT.tfShift_apply_ae` | HRTLean.Frozen.TfShiftApplyAe | 70–74 | MATCH | standard | PASS |
| `HRT.projTF_linearIndependent` | HRTLean.Frozen.Prop31 | 349–351 | MATCH | standard | PASS |
| `HRT.exceptionalSet_encard_le` | HRTLean.Frozen.Thm35 | 514–523 | MATCH (D-3, D-4, D-5) | standard | PASS |
| `HRT.ceil_sqrt_le_finrank_gaborSpan` | HRTLean.Frozen.Cor38 | 633–635 | MATCH | standard | PASS |
| `HRT.countingFn_superadditive` | HRTLean.Frozen.Prop39 | 654–660 | MATCH (D-6) | standard | PASS |

## Findings and resolutions

1. LOW. The Phase 1 scope boundary was not recorded: Theorem 3.3, Remarks 3.2/3.4, Lemma 2.1(3)
   and Lemma 2.2 sit in §2–3 but are not anchors or graph nodes. **Fixed:** ledger entry S-1
   (SCOPE) in `docs/DEVIATIONS.md` and a note in `README.md` defer them to Phase 2 (they are used
   only in §4–5).
2. LOW. PR-7 still said Corollary 3.6 "is not yet proved". **Fixed.**
3. LOW. PR-8 said the slice "is" `E(f,V)` and mentioned "dimension 1". **Fixed:** "is contained
   in `E(f,V)`, finite by Theorem 3.5 when `dim V ≥ 2` and at most one point when `dim V ≤ 1`".
4. INFO. The `eq:modulus` edge of `cor:ae` lacked a route note. **Fixed.**
5. INFO. "Audit pending" markers in the graph and README. **Fixed:** they cite this file.
6. INFO. `hN` is unused in the provider (the result also holds for N = 0); the frozen statement
   keeps the source premise. No change.
7. INFO. `Provider/Cor36` imports `Provider/Prop39` for `finite_exceptionalSet` (sealed and
   audited). No change.
8. INFO (pre-existing). `Infra/Character.lean` feeds the frozen `modulation` body without a
   closure hash; unchanged since bea2169 and pinned in meaning by the sealed `tfShift_apply_ae`.
   Still OPEN as a process item.
9. INFO. A Python bytecode file under `scripts/__pycache__/` was tracked. **Fixed:** untracked and
   ignored.
10. INFO. Graph topology (TOPOLOGY_STATUS PROPOSED, no GLOBAL_REVIEWER) was never reviewed. Does
    not affect the Lean closure; left OPEN.

After the fixes (documentation, graph labels, `.gitignore` only): guards and graph linter re-run
and pass. No Lean file changed.
