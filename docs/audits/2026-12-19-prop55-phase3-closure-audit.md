# Seal audit: Proposition 5.5 and ‖g_d‖ = 1, and Phase 3 closure check

- Manifest ids:
  - `exceptionalSet_gaborSpan_gaussWin_v1` (`HRT.exceptionalSet_gaborSpan_gaussWin`,
    `HRTLean/Frozen/Prop55.lean`). Provider `HRT.Provider.exceptionalSet_gaborSpan_gaussWin`
    (`HRTLean/Provider/Prop55.lean`). Support: `HRTLean/Infra/GaussProp55.lean`, which uses
    `Infra/GaussGram.lean` and `Infra/GaussSharp.lean`.
  - `norm_gaussWin_v1` (`HRT.norm_gaussWin`, `HRTLean/Frozen/NormGaussWin.lean`). Provider
    `HRT.Provider.norm_gaussWin` (`HRTLean/Provider/NormGaussWin.lean`). Sealed at the freeze.
  - Definitions in the statement: `gaussWin_v1`, `nondegMatrix_v1`, and the earlier
    `exceptionalSet_v1`, `gaborSpan_v1`, `tfShift_v1` (with `modulation_v1`, `translation_v1`,
    `character_v1`, `Phase_v1`, `Rd_v1`, `L2_v1`).
- Source: Proposition 5.5 (`prop:gauss-nondeg`), `source/arxiv_version.tex` L1392-L1394, proof
  L1396-L1402. M_{z₀}: L218 and L1345-L1349. g_d: L874-L876. Source sha256 `365cb4a3…dc18`. This
  equals the manifest revision and `source/SHA256SUMS`.
- Rulings used: R13, R16, R17, R18 (`docs/approvals/2026-12-19-phase3-proposal.md`,
  `docs/approvals/2026-12-19-phase3.md`), ledger D-12, D-15, D-16, S-3, and route PR-18
  (`docs/DEVIATIONS.md`; approved in `docs/approvals/2026-12-19-routes.md`, third approval).
- Commits:
  - Freeze, the trusted statement base: 2ef5a52.
  - Seal, the audited commit: 0ead622. Between them: 88d4981 (route proposal), cc5b7c3 (proofs),
    94947d8 (graph).
- Auditor: independent reviewer agent with a refute-first brief. It did not write any of the
  audited code, statements or rulings.
  - It worked in its own worktree `/tmp/audit-p3b/wt` at 0ead622, sharing only `.lake/packages`
    (symlink).
  - It changed no file in `/home/user/HRTLean`. `git status --short` there was empty before and
    after, and all nine package checkouts are clean.
  - Mutation tests ran in the audit worktree only, and each was reverted with `git checkout`.
  - At the end the worktree was removed with `git worktree remove --force /tmp/audit-p3b/wt`.
    `git worktree list` then showed only `/home/user/HRTLean` at 0ead622 (main), and
    `git status --short` was empty.
  - Another auditor worked in `/tmp/audit-p3a` at the same time; it was not touched.
- Scratch files and logs:
  - `/tmp/audit-p3b/scratch/{axioms,walk,probe55,consume,types,types_all,types_diff,refs}.lean`
  - `/tmp/audit-p3b/tools/hashes.py`
  - `/tmp/audit-p3b/{build.log,axioms.out,walk.out,leanchecker.log,abi.txt,probe55.out}`
- Date: 2026-12-20.

## Verdicts

| Object | Module | Source lines | Statement | Axioms | Result |
|---|---|---|---|---|---|
| `HRT.exceptionalSet_gaborSpan_gaussWin` | `HRTLean.Frozen.Prop55` | L1392-L1394 | MATCH (draft text == frozen text; frozen type == provider type) | propext, Classical.choice, Quot.sound | PASS: PROVED |
| `HRT.norm_gaussWin` | `HRTLean.Frozen.NormGaussWin` | L876 | MATCH (draft text == frozen text; frozen type == provider type) | propext, Classical.choice, Quot.sound | PASS: PROVED |

- **Part 1 (seal audit of Proposition 5.5 and `norm_gaussWin`): PASS.** There is no BLOCKER,
  HIGH or MEDIUM finding. The following all check out:
  - seal mechanics: only the proof body changed since the freeze, and the manifest state is
    SEALED;
  - all hashes, recomputed independently from git blobs, at both commits;
  - ABI 45/45 and the build;
  - the four guards, and nine of ten mutations (the tenth is a known linter gap);
  - axioms, by `#print axioms` and by an independent constant walk;
  - kernel replay;
  - statement fidelity: an independent transcription with every definition unfolded by hand is
    closed by the frozen export; the five-bin table has 0 EXCESS; non-vacuity is shown for d = 1
    with two points;
  - the derivative is the same `fderiv`, of the same map at the same base point, as in the frozen
    `nondegMatrix`;
  - `Matrix.PosDef` has its intended meaning;
  - the proof follows route PR-18, and the mathematics of the key lemmas is sound.
- **Part 2 (Phase 3 closure check): PASS on everything this audit can check, with LOW
  documentation and process items. Phase 3 can be closed once the conditions below are met.**
  - All 45 anchors are SEALED, including the nine Phase 3 anchors. Hashes match 45/45 and ABI
    matches 45/45.
  - `HRTLean/` has no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`,
    `unsafe`, `partial` (as a keyword) or `@[csimp]`, and no metaprogramming or `set_option`.
  - All 45 exports use exactly `propext`, `Classical.choice` and `Quot.sound`, as do the 24
    provider exports and 13 key helpers. I checked this with `#print axioms` and with an
    independent walk.
  - Kernel replay gives rc=0 on 83/83 modules.
  - `HRTLean.lean` imports all 83 modules, and the root builds.
  - The six Phase 3 roots in the graph agree with the manifest and the code. The external nodes
    `ext:hrt96` and `ext:poincare-separation` are proved in Lean, adequately for the use made of
    them.
  - The route rows PR-15 to PR-18 are RULED, and the approvals, S-3 and README agree with the
    code.
  - **Conditions for closing Phase 3:**
    1. The independent seal audit of the other four Phase 3 theorem anchors passes and is
       recorded under `docs/audits/`. Those anchors are `inv_le_gramEig_gaussWin`,
       `exists_gramEig_gaussWin_le`, `effExceptionalSet_gaussWin_cover_volume` and
       `exists_le_volume_effExceptionalSet_gaussWin`; their proofs are assigned to the other
       auditor, and this report checked only their mechanics, axioms, replay and graph rows.
    2. This report is recorded under `docs/audits/`.
    3. README and the DEVIATIONS header are updated (F9, F10).

VERDICT: PASS

## Findings

### Part 1 (Proposition 5.5, `norm_gaussWin`)

- **F1. INFO (tooling).** The orchestrator's `stmt_check.py` was not run. The Phase 2 closure
  audit found that its driver does not compile on Lean 4.37.1 (finding 1 there). In its place I
  used four checks:
  - **(a)** The frozen declaration text is byte-identical to the approved draft
    (`docs/approvals/2026-12-19-Phase3Draft.lean.txt`). This holds for both theorems and for the
    `gaussWin` and `nondegMatrix` bodies.
  - **(b)** The elaborated frozen type is `==` to the provider type, for both theorems.
  - **(c)** An independent transcription, with every project definition unfolded by hand, is
    closed by the frozen export (Evidence 7, P1).
  - **(d)** The frozen prefix hash is unchanged since the freeze.
- **F2. INFO.** `hd : 1 ≤ d` is not used by the proof.
  - The build warns at `HRTLean/Provider/Prop55.lean:33:43` ("Variable name `hd` is not
    explicitly referenced").
  - The statement is also true at d = 0, where Phase 0 is a point. So the binder is the harmless
    R2 convention, as the statement audit noted (F10 there). It is not vacuity: the other
    hypothesis, Λ, is used.
- **F3. INFO.** The `DifferentiableAt` conjunct is a RULED strengthening (R16, R17).
  - It concerns exactly the map and base point used in `nondegMatrix`:
    `fun z : Phase d => tfShift (w + z) (gaussWin d)` at `0`.
  - `HRT.Gauss.posDef_nondegMatrix_gauss` sets `D := fderiv ℝ (fun z => tfShift (w + z)
    (gaussWin d)) 0` and proves `nondegMatrix (gaussWin d) V w i j = (inner ℂ (P (D (e i)))
    (P (D (e j)))).re` by `rfl` (`Infra/GaussProp55.lean:597-598`).
  - My P1 also ends in `rfl` against the unfolded definition.
  - The statement audit (F7 there) notes that for d ≥ 1 the conjunct is implied by `PosDef`.
- **F4. INFO (route text vs code).** PR-18 writes the product as ∏_{j≠i} max(1, dist(z_j,z_i)⁻²).
  - `HRT.Gauss.norm_sq_coeff_le_gen` takes ∏ over all j. The factor at j = i is
    `max 1 ((0^2)⁻¹) = max 1 0 = 1` (Lean's `0⁻¹ = 0`; proved as `hPK` at
    `Infra/GaussProp55.lean:65-66`), so the two are equal.
  - PR-18 also states the lower bound dist(π(λ + sv)g_d, V) ≥ c s‖v‖. The code realizes it as a
    contradiction with explicit constants:
    - B = max(1, 4/ρ²), A = 4^n (n+1)! Bⁿ, ε = 1/(2√A);
    - the chain gives 1 ≤ Aε² = 1/4.
  - Both are the same argument; neither is a deviation.
- **F5. LOW (process).** `norm_gaussWin_v1` had no independent audit before this one.
  - It was sealed at the freeze (2ef5a52).
  - The Phase 3 statement audit predates the declaration: its F3 asked for it, and its verdict
    table does not list it.
  - Its proof was adapted from that reviewer's probe P2 ("Resolutions", F3), so that reviewer is
    not independent of the proof.
  - This audit performs the full seal checks (Evidence 1-6 and 8), and they find no defect:
    - the frozen body is `by exact HRT.Provider.norm_gaussWin d`;
    - the provider proof is byte-identical to the approved draft's proof (1374 bytes);
    - frozen type `==` provider type;
    - axioms are the standard three, and the replay gives rc=0;
    - the statement matches L876.

  The requirement "every anchor has a recorded independent seal audit" is met for this anchor once
  this report is recorded.
- **F6. INFO.** `norm_gaussWin` carries no `1 ≤ d`, so it does not follow the R2 convention.
  - It is a harmless strengthening: it is true for every d, and the graph's SOURCE_HYPOTHESES says
    `d >= 0`.
  - The frozen docstring "Proved in this draft." is draft wording in a frozen file. It is
    cosmetic, and it cannot be changed without a successor version.
- **F7. INFO (process).** The graph credits Proposition 5.5 before its audit.
  - The seal commit sets `LEAN_STATUS: PROVED` for `prop:gauss-nondeg`, before any independent
    seal audit. `README.md` correctly says "Independent seal audits: pending".
  - Earlier seals followed the same practice (Phase 2 closure audit, finding 2). This PASS makes
    the point moot for this node.
- **F8. INFO (pre-existing).** The `definition_closure` of `exceptionalSet_gaborSpan_gaussWin_v1`
  omits `HRTLean/Frozen/Defs/Character.lean`.
  - `tfShift → modulation` uses `character`. The Phase 2 audit (finding 4) recorded the same
    omission.
  - The closure also omits `HRTLean/Infra/Character.lean`, which `Defs/Modulation.lean` imports.
    The statement of its `memLp_character_mul` fixes the function under `toLp` in `modulation`'s
    body.
  - Mitigation:
    - `Character.lean` is pinned by `character_v1`'s own `full_file_sha256`, which matches.
    - `Infra/Character.lean` has not changed since the Phase 1 freeze (bea2169).
    - The sealed frozen `HRT.tfShift_apply_ae` pins π(z)f(t) = e^{2πi b·t} f(t − a) a.e.
  - So the meaning of `tfShift` at 0ead622 is the source's.

### Part 2 (Phase 3 closure)

- **F9. LOW (documentation).** The header paragraph of `docs/DEVIATIONS.md` (L11-L15) is out of
  date.
  - It records only the approvals of R1-R12 and PR-1 to PR-11.
  - It does not mention R13-R18 (`docs/approvals/2026-12-19-phase3.md`) or PR-12 to PR-18 (the
    second and third approvals in `routes.md`).
  - The Status cells of PR-12 to PR-18 and D-12 to D-16 are correct ("RULED 2026-12-19").
- **F10. LOW (documentation/process).** The README needs updating once the audits are recorded.
  - At 0ead622, `README.md` says "Independent seal audits: pending". Its Phase 3 rows read
    "PROVED (sealed)" or "PROVED (sealed at freeze)", without "independent seal audit PASS".
  - This is accurate for what was recorded until now.
  - Once this report and the other Phase 3 seal audit are recorded, the README should say so and
    state that Phase 3 is closed, as it does for Phases 1 and 2.
  - The definitions row reads "FROZEN"; the manifest state is SEALED. This is cosmetic.
- **F11. INFO (pre-existing).** The graph topology was never independently reviewed.
  - All 74 nodes have `TOPOLOGY_STATUS: PROPOSED` and `REVIEWER: -`.
  - `GLOBAL_REVIEWER` and `GLOBAL_REVIEW_REF` are `-`.
  - `proof_depgraph.py … --check --require-reviewed` exits 1 with 76 review-gate diagnostics.
  - The Phase 1 and Phase 2 closure audits recorded the same.
- **F12. INFO (tooling, pre-existing).** The graph linter does not compare a frozen node's
  `LEAN_STATUS` with the manifest state.
  - A mutation that set `prop:gauss-nondeg` to NOT_STARTED still exited 0.
  - I checked the agreement by hand: 22/22 frozen-anchor nodes are SEALED / PROVED, with
    `LEAN_REF`, `FROZEN_DECL`, `FROZEN_FILE` and `FROZEN_ABI_SHA256` equal to the manifest.
- **F13. INFO.** The build is no longer warning-free. It has 11 warnings, all in Phase 3 files and
  none of them a `sorry` warning:
  - deprecations: `if_pos`/`if_neg` ×4, `Set.mem_setOf_eq` ×2, `Real.exp_nat_mul`;
  - unused `hd` in `Provider/Prop55.lean` and `Provider/Prop42Lower.lean`;
  - unused `hc` in `Infra/GaussSharp.lean:71`;
  - one unused simp argument.
- **F14. INFO.** The two external nodes are proved in Lean.
  - **`ext:hrt96`:** its `LEAN_REF` `HRT.Gauss.norm_sq_coeff_le_gen` is a quantitative coefficient
    bound, not the literal "linearly independent". I derived the node's conclusion
    (`LinearIndependent ℂ (fun j => tfShift (Z j) (gaussWin d))` for injective `Z`) from it in
    seven lines, sorry-free (`scratch/consume.lean`). Its use in Proposition 5.5 is the bound
    itself.
  - **`ext:poincare-separation`:** its `LEAN_REF` `HRT.le_gramEig_of_riesz_on` proves the
    Riesz-bound form: an η-Riesz bound on coefficient vectors supported on a (k+1)-set gives
    η ≤ λ_{k+1}(G). This is "λ_{k+1}(G) ≥ λ_min(G_S)" for Gram matrices, since λ_min(G_S) is the
    best such η. It does not cover an arbitrary Hermitian G. The node's `LEAN_NOTE` says "proved
    for the form used", and its single use (`Infra/GaussGram.lean:552`, Prop 4.2 lower bound) is
    a Gram matrix.
- **F15. INFO.** Two frozen/provider type pairs differ only in auxiliary proof constants.
  - Of the 24 theorem anchors, 22 have `frozen.type == provider.type`. The other two are
    `effExceptionalSet_subset_iUnion_closedEBall` (Phase 2) and `exists_gramEig_gaussWin_le`
    (Phase 3).
  - In each of these two the only difference is the auxiliary proof constant `…._proof_2`
    (frozen) versus `HRT.Provider.…._proof_2`. The types are equal after erasing proofs, and
    `isDefEq` is true (`scratch/types_diff.lean`).
  - `docs/approvals/2026-12-19-phase3.md` records this for `exists_gramEig_gaussWin_le` (the
    `Fin.mk` proof argument). It is harmless.
- **F16. INFO (layering).** `Infra/GaussGram.lean` imports `Provider.Lemma22` and
  `Provider.Prop46`.
  - It uses only their helper lemmas `inner_sum_eigenvectorBasis_smul` and
    `exists_norm_sum_tfShift_sub`, not anchor exports.
  - The frozen-anchor guard accepts this.
  - No anchor export is bypassed: the Theorem 4.3 provider imports the frozen `Prop42Lower` and
    `Lemma22`.
- **F17. INFO (environment).** During the full kernel replay, `leanchecker` on
  `HRTLean.Frozen.Cor49Ineq` was killed by the kernel for lack of memory (rc=137). The memory was
  shared with the concurrent auditor. I re-ran that module alone and it gave rc=0 (27 s).

## Evidence

### 1. Seal diff, hashes, manifest
- `git diff --stat 2ef5a52 0ead622` touches 20 files. The only changes under `HRTLean/Frozen/`
  are one line in each of the five DRAFT_SORRY theorem files: `by sorry` → `by exact
  HRT.Provider.<name> <binders>`.
  - For Prop 5.5 the new body is `  by exact HRT.Provider.exceptionalSet_gaborSpan_gaussWin hd Λ`.
    It is 1 line and 64 bytes, within `seal_limits` (3 lines / 240 bytes).
  - The explicit binders are `hd Λ`, in order; `{d}` is implicit.
- The manifest diff consists of five `"state": "DRAFT_SORRY"` → `"SEALED"` lines and nothing else.
- Nothing changed in `HRTLean/Frozen/Defs/`, `scripts/`, `lakefile.toml`, `lake-manifest.json`,
  `lean-toolchain` or `source/`.
- File history:
  - `git log -- HRTLean/Frozen/Prop55.lean`: 2ef5a52 and 0ead622 only.
  - `Frozen/NormGaussWin.lean`, `Provider/NormGaussWin.lean`, `Frozen/Defs/GaussWin.lean` and
    `Frozen/Defs/NondegMatrix.lean`: 2ef5a52 only.
  - `Provider/Prop55.lean`: 2ef5a52 (stub) and cc5b7c3 (proof).
- Independent recomputation from git blobs (`/tmp/audit-p3b/tools/hashes.py`, same split as the
  guard):
  - 2ef5a52: 45 ok / 0 bad (40 SEALED, 5 DRAFT_SORRY; the Prop 5.5 body is `by sorry`).
  - 0ead622: 45 ok / 0 bad (45 SEALED).
  - Prefix, suffix, `full_file_sha256` and every `definition_closure` hash match.
  - The Prop 5.5 prefix hash `1eaf3a84…` is the same in both commits. So is the
    `norm_gaussWin` prefix hash `8a55ed27…`, whose body is
    `by exact HRT.Provider.norm_gaussWin d` in both.
- The manifest sha256 at 0ead622 is `bd4dd513…31ec86`. It equals the `FROZEN_MANIFEST` pin at
  `graph/DEPGRAPH.md:10`.
- Manifest entries:
  - `implementation` = `HRTLean.Provider.Prop55` / `HRT.Provider.exceptionalSet_gaborSpan_gaussWin`
    and `HRTLean.Provider.NormGaussWin` / `HRT.Provider.norm_gaussWin`;
  - `split_policy` NOT_SPLIT;
  - `draft_allowlist` empty;
  - source ranges `1392-1394` and `876`;
  - `manifest_state` `AUTHOR_APPROVED`.
- Timing of the route approval:
  - PR-15 to PR-18 were proposed in 88d4981 (00:51 UTC).
  - They were approved at 20:08 America/New_York, which is 01:08 UTC (`routes.md`, third
    approval).
  - They were sealed in 0ead622 (01:15 UTC). The seal therefore follows the ruling.

### 2. Guards (worktree, 0ead622)
| Command | Output | rc |
|---|---|---|
| `check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json` | `FROZEN-ANCHOR GUARD OK` | 0 |
| `check_lean_modules.py --root .` | `PASS (84 Lean files, 0 comparator configurations)` | 0 |
| `check_duplicate_names.py --root . --library HRTLean` | `PASSED (83 files)` | 0 |
| `proof_depgraph.py --db graph/DEPGRAPH.md --check` (also with `--source-root . --require-all-reachable`) | silent | 0 |

Mutations, each reverted with `git checkout` afterwards:

| Mutation | Result |
|---|---|
| Seal body without `Λ` | GUARD FAILED rc=1 |
| Binders swapped (`Λ hd`) | GUARD FAILED rc=1 |
| `by simpa using …` body | GUARD FAILED rc=1 |
| Manifest state set back to DRAFT_SORRY | GUARD FAILED rc=1 |
| `theorem junk : False := sorry` in `Infra/GaussProp55.lean` | GUARD FAILED rc=1 |
| `Provider/Prop55.lean` imports `Frozen.Prop55` | GUARD FAILED rc=1 |
| `nondegMatrix` body: `Vᗮ.starProjection` → `V.starProjection` | GUARD FAILED rc=1 |
| Statement: `tfShift (w + z)` → `tfShift (z + w)` | GUARD FAILED rc=1 |
| `prop:gauss-nondeg` PROVED → NOT_STARTED in the graph | linter rc=0 (F12) |

### 3. Build
- `lake build HRTLean` in the fresh worktree exited with rc=0: `Build completed successfully
  (18615 jobs)`.
- 84 `HRTLean` modules were built from source; no package was rebuilt.
- There were 11 warnings, listed under F13, and no `sorry` warning.
- Every line of the new Prop 5.5 files is at most 100 characters (maximum 98).

### 4. ABI
- `python3 scripts/compute_abi.py manifest/frozen-anchors.json` took 232 s, rc=0, and printed 45
  lines.
- **45/45** match the manifest `abi_sha256` by export name. Examples:
  - `HRT.exceptionalSet_gaborSpan_gaussWin` gives `d0f78742…6fea8`;
  - `HRT.norm_gaussWin` gives `5636dc8e…241c0`.

### 5. Axioms
- `#print axioms` (`scratch/axioms.lean`, `import HRTLean`) was run on 82 constants:
  - the 45 exports;
  - the 24 provider exports;
  - 13 key helpers: the 8 named in the brief, plus `exceptionalSet_gaborSpan_gauss`,
    `norm_sq_le_gen`, `inner_tfShift_gaussWin`, `D0` and `Krem`.

  All 82 give `[propext, Classical.choice, Quot.sound]`.
- Independent walk (`scratch/walk.lean`, run with `lake env lean --run`):
  - The file imports only `Lean`. It loads the environment with
    `importModules #[HRTLean] (loadExts := false)`, so no project initializer or syntax runs.
  - It walks types, values (`thmInfo`, `defnInfo`, `opaqueInfo`), constructors, inductive
    families and recursor rules.
  - It flags non-safe definitions, unsafe constants and missing constants.
  - Results:
    - All 82 roots have exactly `Classical.choice, Quot.sound, propext`, no flags and no missing
      constants.
    - `HRT.exceptionalSet_gaborSpan_gaussWin` has a closure of 55566 constants, 167 of them
      `HRT.*`.
    - `HRT.norm_gaussWin` has a closure of 50252 constants, 13 of them `HRT.*`.
    - The whole loaded environment (833581 constants) has **no axiom, unsafe, partial or opaque
      constant declared in any `HRTLean` module**.
  - Controls:
    - root `sorryAx` → `axioms=[sorryAx]`;
    - a nonexistent name → flagged `missing`;
    - `Nat.add` → no axioms.

### 6. Kernel replay
- `lake env leanchecker <Module>` (never `--fresh`) was run sequentially on all 83 modules under
  `HRTLean/`, in 449 s.
  - Result: rc=0 on 82; `HRTLean.Frozen.Cor49Ineq` was OOM-killed (rc=137), and its re-run gave
    rc=0 (F17). So **83/83** replay with rc=0.
  - This includes `HRTLean.Frozen.Prop55` (5 s), `HRTLean.Frozen.NormGaussWin` (9 s),
    `HRTLean.Provider.Prop55`, `HRTLean.Provider.NormGaussWin`, `HRTLean.Infra.GaussProp55`,
    `HRTLean.Infra.GaussGram` and `HRTLean.Infra.GaussSharp`.
- `leanchecker -v HRTLean.Frozen.Prop55` prints `replaying HRTLean.Frozen.Prop55`.
- Control: a nonexistent module gives rc=1 ("Could not find any oleans").
- The root `HRTLean.lean` holds only imports, so it was not replayed separately.

### 7. Statement fidelity (Proposition 5.5, L1392-L1394; rulings R16, R17, R2)

Independent reconstruction from the raw TeX:
- **Premises.**
  - V = span{π(λ_j)g_d : 1 ≤ j ≤ m}, with λ_1, …, λ_m ∈ ℝ^{2d} distinct.
  - §5 standing assumptions (L1179): d ≥ 1, m ≥ 2, dim V = m, E ≠ ∅.
  - R17 drops m ≥ 2. The other standing assumptions follow from the conclusion when Λ ≠ ∅.
- **Conclusion.**
  - E(g_d,V) = {λ_1, …, λ_m}, with E(f,V) = {z : π(z)f ∈ V} (L83).
  - M_{λ_i} is positive definite for every i.
  - M_{z₀} is "the real part of the 2d×2d Gram matrix of the first-order partial derivatives of
    z ↦ π(z₀+z)f at z = 0, projected onto V^⊥" (L218). Equivalently,
    M_ij = Re⟨(I−P_V)∂_i, (I−P_V)∂_j⟩ (L1345-L1349).
  - The coordinates are z = (a, b): first the d time coordinates, then the d frequency
    coordinates.
  - π(a,b)f(t) = e^{2πib·t}f(t−a) (L74).
- **g_d.** g_d(x) = 2^{d/4}e^{−π|x|²}, with ‖g_d‖_{L²} = 1 (L874-L876).

Lean checks (`scratch/probe55.lean`, compiled with rc=0 and no `sorry` in the file):
- **P0.** `∃ h, gaussWin d = MemLp.toLp (fun x => ((2:ℝ)^((d:ℝ)/4) * Real.exp (-Real.pi *
  ‖x‖^2) : ℂ)) h` holds by `⟨_, rfl⟩`. So the body is the literal formula, with `Real.pi` and the
  Euclidean `‖x‖` on `EuclideanSpace ℝ (Fin d)`.
- **P1.** I wrote my own transcription, with `exceptionalSet`, `gaborSpan` and `nondegMatrix`
  unfolded by hand:
  - E = `{z | tfShift z g ∈ Submodule.span ℂ ((fun z => tfShift z g) '' Λ)}` and `= (Λ : Set _)`;
  - `DifferentiableAt ℝ (fun z => tfShift (w + z) g) 0`;
  - the matrix `Matrix.of fun i j => (inner ℂ (Vᗮ.starProjection (fderiv ℝ (fun z => tfShift
    (w + z) g) 0 (e i))) (… (e j))).re` is `IsHermitian`, and
    `∀ x ≠ 0, 0 < ∑ i, ∑ j, x i * M i j * x j`;
  - `e (inl l) = toLp (single l 1, 0)` (time a_l) and `e (inr l) = toLp (0, single l 1)`
    (frequency b_l).

  The transcription is closed by `HRT.exceptionalSet_gaborSpan_gaussWin hd Λ`, through
  `PosDef.dotProduct_mulVec_pos` and a final `rfl`. So the same `fderiv` of the same map at the
  same base point appears in both.
- **P2.** For finite-dimensional V = `gaborSpan (gaussWin d) Λ`,
  `Vᗮ.starProjection u = u − V.starProjection u`, which is the source's (I − P_V).
- **P3.** `fderiv ℝ (fun z => tfShift (0 + z) (gaussWin d)) 0 = Gauss.D0`. `Gauss.coeFn_D0`
  shows that `D0 h` is a.e. `2π (∑_l (a_l + i b_l) t_l) g_d(t)`. This is the source's
  L_z g_d = 2π((a+ib)·x)g_d (L1398).
- **P4 (non-vacuity, d = 1, Λ = {0, z₁} with z₁ = (e_0, 0), #Λ = 2).**
  - The frozen export gives π(z₂)g_1 ∉ V for z₂ = (2e_0, 0).
  - It gives `0 < M_w i i` for both w ∈ Λ and every index i.
- **P5 (PosDef has teeth).** `¬ (nondegMatrix (gaussWin 1) ⊤ 0).PosDef`, since Vᗮ = ⊥ makes the
  matrix 0.
- **`Matrix.PosDef`** (printed): `M.IsHermitian ∧ ∀ ⦃x : n →₀ R⦄, x ≠ 0 → 0 < x.sum fun i xi =>
  x.sum fun j xj => star xi * M i j * xj`.
  - Here R = ℝ, with the usual order and trivial `star`. So the conjunct says that M is symmetric
    and the quadratic form is positive on nonzero vectors (the index set `Fin d ⊕ Fin d` is
    finite).
  - Its meaning does not depend on the index order.
- **Other definitions.**
  - `HasOrthogonalProjection` is a Prop class, so the projection does not depend on the instance.
  - The real part makes the Gram orientation and Mathlib's conjugate-linear first slot
    irrelevant (I-1).
- **Text equality.**
  - The frozen theorem text (docstring through `:=`) is byte-identical to the approved draft.
  - The `gaussWin` and `nondegMatrix` bodies in the frozen files occur verbatim in the draft.

Elaborated type (`pp.numericTypes`): `∀ {d : ℕ}, (1:ℕ) ≤ d → ∀ (Λ : Finset (Phase d)),
exceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ) = ↑Λ ∧ ∀ w ∈ Λ, DifferentiableAt ℝ
(fun z => (tfShift (w + z)) (gaussWin d)) (0 : Phase d) ∧ (nondegMatrix (gaussWin d) (gaborSpan
(gaussWin d) Λ) w).PosDef`.

Five-bin table (expanded through `exceptionalSet`, `gaborSpan`, `nondegMatrix`, `gaussWin`,
`tfShift`, `Phase`, `L2`, `Rd`):

| Binder (in order) | Bin | Source / ruling |
|---|---|---|
| `{d : ℕ}` | TYPING | ℝ^d, ℝ^{2d} (L1393) |
| `hd : 1 ≤ d` | STANDING (+ R2) | §5 standing "d ≥ 1" (L1179); D-2. It is unused, and the statement also holds at d = 0 (F2) |
| `Λ : Finset (Phase d)` | SOURCE (+ R17) | L1393 "distinct λ_1, …, λ_m ∈ ℝ^{2d}"; R17/D-16: every finite Λ, any m |
| V := `gaborSpan (gaussWin d) Λ` (not a binder; part of the statement) | SOURCE | L1393 V = span{π(λ_j)g_d} |
| conclusion `exceptionalSet … = ↑Λ` | SOURCE | L1393 |
| conclusion `∀ w ∈ Λ, DifferentiableAt …` | RULED | R16/R17 (D-15, D-16) |
| conclusion `∀ w ∈ Λ, (nondegMatrix …).PosDef` | SOURCE | L1394; M_{z₀} per L218/L1345 and R16 |

Binder counts: SOURCE 1, STANDING 1, TYPING 1, RULED 0 (rulings R17 and R2 qualify two rows),
**EXCESS 0**.

`norm_gaussWin`:

| Binder | Bin | Source / ruling |
|---|---|---|
| `(d : ℕ)` | TYPING | §4.1 "For d ≥ 1" (L874). It is stated for every d, a harmless strengthening (F6) |

The conclusion `‖gaussWin d‖ = 1` is the L² norm of `Lp ℂ 2 volume`, matching L876. Counts:
TYPING 1, **EXCESS 0**.

### 8. Mathematics of the proof (`Provider/Prop55.lean`, `Infra/GaussProp55.lean`)
- **Structure.** The provider is `⟨exceptionalSet_gaborSpan_gauss Λ, fun w hw =>
  ⟨differentiableAt_tfShift_add w, posDef_nondegMatrix_gauss Λ hw⟩⟩`.
  - Term-level consumption chain (`scratch/consume.lean`, `getUsedConstants`): provider →
    three lemmas → `tfShift_notMem_gaborSpan` / `fderiv_notMem_gaborSpan` →
    `norm_sq_coeff_le_gen` → `norm_sq_le_gen` → `coeff_eq_sum_mom`.
  - `posDef_nondegMatrix_gauss` uses `HRT.nondegMatrix`, `fderiv_notMem_gaborSpan`,
    `differentiableAt_tfShift_add` and `Matrix.PosDef.of_dotProduct_mulVec_pos`.
- **`norm_sq_coeff_le_gen` (L113-L128; `norm_sq_le_gen` L57-L111).** The statement is: for Z with Z_j ≠ Z_i for j ≠ i,
  |c_i|² ≤ 4^{N−1} N! ∏_j max(1, dist(Z_j,Z_i)⁻²) ‖∑ c_j π(Z_j)g_d‖².
  - It translates Z_i to 0 with `Provider.exists_norm_sum_tfShift_sub`, which keeps the norm and
    |c_i|, then applies `norm_sq_le_gen`.
  - In `norm_sq_le_gen`, the interpolation identity
    c_i = ∑_S (−1)^{|S|} ∑_κ tcoef·mom comes from p_i = ∏_{k≠i}(1 − ⟨W_k,·⟩/|W_k|²).
  - Each S-term is at most √(∏_{t∈S}|W_t|⁻²)·√(|S|!·Q):
    - Cauchy–Schwarz;
    - `sum_norm_tcoef_sq`;
    - `sum_norm_mom_sq_le_fact`, which takes the single term ℓ = |S| of the exponential series
      Q = ∑_ℓ π^ℓ/ℓ! ∑_κ |mom|² and uses π^ℓ ≥ 1.
  - Then ∏_{t∈S}|W_t|⁻² ≤ ∏_j max(1,|W_j|⁻²), and summing over the 2^{N−1} sets S gives
    |c_i| ≤ 2^{N−1}·√P·√(N!·Q).
  - This is PR-18 (1). It is sound and needs no separation hypothesis.
- **`tfShift_notMem_gaborSpan` (L130-L152; `exceptionalSet_gaborSpan_gauss` L154-L163).**
  - If π(z)g ∈ span, then π(z)g − ∑ a_λ π(λ)g = 0. The configuration Z = (z, λ…) has distinct
    points relative to z, and the coefficient of z is 1.
  - The bound gives 1 ≤ 0.
  - `exceptionalSet_gaborSpan_gauss` adds the trivial inclusion Λ ⊆ E. This proves the first
    conjunct for every finite Λ, so [HRT96] is not assumed.
- **`hasFDerivAt_tfShift_gaussWin` and `norm_rem_sq_le` (L175-L397).**
  - `tfShift_gaussWin_ae`: π(h)g_d(t) = e^{−π|a|²} e^{2π(a·t + i b·t)} g_d(t) a.e. This rests on
    the frozen `tfShift_apply_ae`.
  - The remainder is F(t) = (e^{u} − 1 − u − π|a|²)·g_d(t), where u = 2πW − π|a|² and
    W = a·t + i b·t.
  - The bounds:
    - |e^u − 1 − u| ≤ |u|²e^{|u|}, with |W| ≤ |h||t|;
    - so |F(t)|² ≤ |h|⁴·K₀²·c₂·(1+|t|)⁴e^{4π|t|}e^{−2π|t|²}, which is integrable (`domF 4 (4π)`);
    - hence ‖π(h)g − g − D₀h‖² ≤ K|h|⁴ for |h| ≤ 1.
  - O(|h|²) is o(|h|), which gives `HasFDerivAt (z ↦ π(z)g_d) D0 0`. This is PR-18 (2).
- **`tfShift_add_eq` (L399-L406).** π(w+z) = e^{2πi b_z·a_w}·π(w)π(z), from the composition law
  `tfShift_tfShift` (sealed Phase 1 infrastructure). By hand:
  π(w)π(z)f(t) = e^{2πi b_w·t} e^{2πi b_z·(t−a_w)} f(t−a_w−a_z) = e^{−2πi b_z·a_w} π(w+z)f(t).
  This is the same.
- **`differentiableAt_tfShift_add` (L408-L432).** The map is the product of the smooth scalar
  e^{2πi⟨b_z, a_w⟩} with π(w)∘(z ↦ π(z)g_d), where π(w) is a continuous ℝ-linear map. So it is
  differentiable at 0: chain rule plus product rule.
- **`fderiv_notMem_gaborSpan` (L443-L581).** Suppose D is the derivative at 0 of z ↦ π(w+z)g_d,
  v ≠ 0, and Dv = ∑ a_λ π(λ)g_d ∈ V.
  - ρ is the minimal distance from w to Λ∖{w}.
  - Take r ≤ min(δ₁/2, 1, ρ/2) and s = r/‖v‖. The little-o bound gives
    ‖π(w+sv)g − π(w)g − s∑a_λπ(λ)g‖ ≤ εr.
  - The configuration (w+sv; Λ) has distinct points relative to w+sv:
    - w+sv ≠ w because sv ≠ 0;
    - w+sv ≠ λ for λ ≠ w because dist(λ,w) ≥ ρ > r.
  - The distance factors are at most Bⁿ r⁻²:
    - the factor for λ = w is r⁻², since r ≤ 1;
    - for the other λ, dist(λ, w+sv) ≥ ρ/2, so each factor is at most B.
  - The coefficient bound with |c_0| = 1 gives 1 ≤ 4ⁿ(n+1)!Bⁿr⁻²(εr)² = Aε² = 1/4, a
    contradiction. This is PR-18 (3).
- **`posDef_nondegMatrix_gauss` (L583-L640).**
  - Symmetry: Re⟨x,y⟩ = Re⟨y,x⟩.
  - Quadratic form: `star x ⬝ᵥ M x` = ‖P_{V^⊥}(D v)‖² with v = ∑ x_i e_i (`hq`).
  - v ≠ 0 when x ≠ 0, by reading off the coordinates.
  - P_{V^⊥}(Dv) = 0 ⇔ Dv ∈ V^⊥⊥ = V. V is finite-dimensional, hence complete, so this holds.
  - That contradicts `fderiv_notMem_gaborSpan`.
  - Here D is exactly `fderiv ℝ (fun z => tfShift (w + z) (gaussWin d)) 0`, obtained from
    `differentiableAt_tfShift_add w`.
- **Route.** The proof follows PR-18 (1)–(3) as approved. It does not use (eq:first-order), the
  reduction to λ_i = 0 through ρ(λ_i)*, or the independence of x^γ e^{w·x}. The graph records
  these as unused: `eq:first-order` NOT_STARTED (Phase 4) and `ext:exppoly-indep`
  REPLACED_BY_ROUTE.
- **`norm_gaussWin` (provider).**
  - ‖g‖² = ∫ 2^{d/2} e^{−2π|x|²} dx.
  - `GaussianFourier.integral_rexp_neg_mul_sq_norm` evaluates this to 2^{d/2}(π/2π)^{d/2} = 1.
  - Then ‖g‖ ≥ 0 gives ‖g‖ = 1.
- **Smuggling and vacuity.**
  - No helper carries a premise that is not discharged at its call site.
  - The only unused hypothesis is `hd` (F2).
  - Λ is used.
  - The DifferentiableAt and PosDef conclusions are about the frozen objects (P1).

### 9. Part 2: forbidden constructs (Python scan of all 84 `.lean` files, comments and strings included)
- Patterns scanned, with 0 hits each:
  - `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `csimp`,
    `sorryAx`;
  - `debug.`, `skipKernelTC`, `run_cmd`, `run_elab`, `run_meta`, `run_tac`, `by_elab`, `addDecl`;
  - `elab`, `elab_rules`, `macro`, `macro_rules`, `syntax`, `notation`;
  - `set_option`, `initialize`, `ofReduceBool`, `trustCompiler`, `opaque`, `decide`, `private`;
  - `attribute`, `omit`, `include`.
- `partial` matches only the comments "partial sums" (`Infra/GaussGram.lean:187`) and "partial
  derivatives" (`Frozen/Defs/NondegMatrix.lean:23`). It is never a keyword.
- Attributes used: `@[expose]` (37) and `@[simp]` (2).
- The only `instance` is the known `local instance : Fact ((2 : ℝ≥0∞) ≠ ∞)`
  (`Infra/TFShift.lean:116`).
- Every `Lean.` hit is an `HRTLean.*` module name.
- The independent walk found no axiom, unsafe, partial or opaque constant declared in any
  `HRTLean` module (Evidence 5).

### 10. Part 2: anchors, imports, graph, documentation
- **Anchors.**
  - The manifest has 45 entries, all SEALED: 21 definitions and 24 theorems. Recomputed hashes
    match 45/45, and ABI matches 45/45.
  - The nine Phase 3 ids are `gaussWin_v1`, `thetaGauss_v1`, `nondegMatrix_v1`,
    `norm_gaussWin_v1`, `inv_le_gramEig_gaussWin_v1`, `exists_gramEig_gaussWin_le_v1`,
    `effExceptionalSet_gaussWin_cover_volume_v1`,
    `exists_le_volume_effExceptionalSet_gaussWin_v1` and `exceptionalSet_gaborSpan_gaussWin_v1`.
    All nine are SEALED.
  - For each of the five newly sealed theorems, the body is `by exact HRT.Provider.<name>`
    applied to its explicit binders in order, and the guard's `seal_body_ok` accepts it.
  - Of the 24 theorem anchors, 22 have frozen type `==` provider type. For the other two, the
    types are equal up to auxiliary proof constants (F15).
- **Imports.**
  - `HRTLean.lean` imports all 83 modules under `HRTLean/` (45 Frozen, 24 Provider, 14 Infra).
    `comm` of the file list against the import list is empty.
  - The root holds only the `module` header and imports. It builds (Evidence 3).
- **Graph (`graph/DEPGRAPH.md`).** It has 74 nodes, and its pin matches the manifest.
  - The six Phase 3 roots are `prop:gauss-eig.lower`, `prop:gauss-eig.order`,
    `cor:gauss-measure.bound`, `cor:gauss-measure.sharp`, `prop:gauss-nondeg` and
    `sec4.1#gauss-norm`. Each has:
    - `LEAN_STATUS: PROVED`;
    - `LEAN_REF` equal to the frozen export;
    - `FROZEN_ANCHOR_ID`, `FROZEN_FILE` and `FROZEN_ABI_SHA256` equal to the manifest, whose state
      is SEALED.
  - The same agreement holds for all 22 frozen nodes.
  - Two theorem anchors have no node of their own: `tfShift_apply_ae_v1` and `gramEig_unique_v1`.
    The latter is named in `sec2.3#gram-eig`'s `LEAN_REF`, as recorded earlier.
  - All 83 distinct `LEAN_REF` names exist in the environment (`scratch/refs.lean`).
  - Phase 3 route nodes:
    - `prop:gauss-nondeg#coeff`, `prop:gauss-eig#moments`, `prop:gauss-eig.order#moments` and
      `cor:gauss-measure.sharp#taylor` are PROVED_HELPER_BY_ROUTE, with `LEAN_REF`s that exist.
    - The source routes `#hermite`, `#source` and `rem:sharp` are NOT_STARTED, with `ROUTE_FOR`
      set.
  - Other statuses:
    - `eq:hermite-coef`, `eq:fock-orth`, `eq:Rk` and `ext:exppoly-indep` are REPLACED_BY_ROUTE.
    - `eq:first-order` is NOT_STARTED (Phase 4; S-3).
    - `sec2.1#weyl` is PARTIAL. The ρ relation is not formalized, and the Prop 5.5 route uses only
      the π composition law, which is proved.
  - External nodes:
    - `ext:hrt96` → `HRT.Gauss.norm_sq_coeff_le_gen`. The node's literal conclusion is derived
      from it (F14).
    - `ext:poincare-separation` → `HRT.le_gramEig_of_riesz_on`, in the Riesz form used (F14).
    - Both use only the standard axioms.
- **Documentation.**
  - `docs/DEVIATIONS.md` has rows PR-15 to PR-18 with Status "ROUTE (statement unchanged), RULED
    2026-12-19", and D-12 to D-16 RULED.
  - S-3 lists the Phase 3 items that are not frozen: Prop 5.2 to Phase 4; the l.969, l.1404-1406
    and l.234 consequences; the Hermite and Fock equations. This agrees with the code: none of
    them is frozen, and no Lean proof needs them.
  - `docs/approvals/2026-12-19-routes.md` (third approval) and `2026-12-19-phase3.md` agree with
    the manifest (approval refs, split groups for Prop 4.2 and Thm 4.3).
  - The PR-18 text matches the code (F4).
  - The README Phase 3 table agrees with the manifest and says "Independent seal audits:
    pending" (F10). The DEVIATIONS header is out of date (F9).

## Memory

Memory was not consulted. Nothing in this report comes from memory.

VERDICT: PASS

## Resolutions (orchestrator, after the audit)

- Closure condition 1: the companion seal audit of the other four Phase 3 anchors passed
  (`docs/audits/2026-12-19-prop42-thm43-seal-audit.md`, VERDICT PASS); its one MEDIUM finding
  (the Theorem 4.3 provider cited the provider copy of Lemma 2.2 instead of the frozen export)
  was fixed in the provider only.
- Closure condition 2: this report is recorded here.
- F9 (LOW): fixed. The header of `docs/DEVIATIONS.md` now records the approvals of R13–R18 and of
  the route rows PR-12 to PR-14 and PR-15 to PR-18.
- F10 (LOW): fixed. `README.md` records both audits and the Phase 3 closure.
- F5 (LOW): this audit is the independent seal audit of `norm_gaussWin`; no defect found.
- F1 to F4, F6 to F8 and F11 to F17 (INFO): no change. F6's docstring ("Proved in this draft") is
  in a frozen file and stays as approved.
