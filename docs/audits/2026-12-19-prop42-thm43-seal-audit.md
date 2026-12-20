# Seal audit: Proposition 4.2 (both anchors) and Theorem 4.3 = Theorem C (both anchors)

- Manifest ids and exports (all `state: SEALED`):
  - `inv_le_gramEig_gaussWin_v1`: `HRT.inv_le_gramEig_gaussWin` (`HRTLean/Frozen/Prop42Lower.lean`),
    provider `HRT.Provider.inv_le_gramEig_gaussWin` (`HRTLean/Provider/Prop42Lower.lean`).
  - `exists_gramEig_gaussWin_le_v1`: `HRT.exists_gramEig_gaussWin_le` (`HRTLean/Frozen/Prop42Order.lean`),
    provider `HRT.Provider.exists_gramEig_gaussWin_le` (`HRTLean/Provider/Prop42Order.lean`).
  - `effExceptionalSet_gaussWin_cover_volume_v1`: `HRT.effExceptionalSet_gaussWin_cover_volume`
    (`HRTLean/Frozen/Thm43.lean`), provider `HRT.Provider.effExceptionalSet_gaussWin_cover_volume`
    (`HRTLean/Provider/Thm43.lean`).
  - `exists_le_volume_effExceptionalSet_gaussWin_v1`: `HRT.exists_le_volume_effExceptionalSet_gaussWin`
    (`HRTLean/Frozen/Thm43Sharp.lean`), provider `HRT.Provider.exists_le_volume_effExceptionalSet_gaussWin`
    (`HRTLean/Provider/Thm43Sharp.lean`).
  - Supporting modules (new in this range): `HRTLean/Infra/GaussGram.lean` (588 lines),
    `HRTLean/Infra/GaussUpper.lean` (305 lines), `HRTLean/Infra/GaussSharp.lean` (325 lines).
- Source: `source/arxiv_version.tex`, sha256 `365cb4a3…dc18`, equal to `source/SHA256SUMS` and to
  the manifest `source.revision` of all four anchors. Proposition 4.2 at L884-L892 (proof
  L910-L940), Theorem 4.3 at L944-L950 (proof L952-L958), Remark 4.4 at L960-L969.
- Rulings: R13-R18 (`docs/approvals/2026-12-19-phase3.md`, `docs/approvals/2026-12-19-phase3-proposal.md`),
  ledger rows D-12 to D-16 and S-3, proof routes PR-15, PR-16, PR-17 (`docs/DEVIATIONS.md`,
  approval `docs/approvals/2026-12-19-routes.md`, "Third approval"). Prior statement audit:
  `docs/audits/2026-12-19-phase3-statement-audit.md` (PASS).
- Commits: freeze (trusted statement base) 2ef5a52; seal 0ead622. Range 2ef5a52..0ead622 =
  88d4981 (route proposal), cc5b7c3 (proofs), 94947d8 (graph), 0ead622 (seal).
- Out of scope: the fifth anchor sealed in 0ead622 (`HRT.exceptionalSet_gaborSpan_gaussWin`,
  Prop 5.5, route PR-18, `Infra/GaussProp55.lean`). It is mentioned only where a whole-tree check
  (build, guards, kernel replay, ABI) covers it.
- Auditor: independent reviewer agent with a refute-first brief. It did not write any of the
  audited code. It worked in its own worktree `/tmp/audit-p3a/wt` at 0ead622 (sharing only
  `.lake/packages` by symlink) and changed no file in `/home/user/HRTLean`. The repository and the
  nine package checkouts were clean afterwards; the worktree was removed at the end
  (`git worktree remove --force`, `git status` in `/home/user/HRTLean` empty, HEAD still 0ead622).
  A second worktree `/tmp/audit-p3b/wt` at 0ead622 belongs to another session and was left alone.
  Scratch files: `/tmp/audit-p3a/scratch/{axioms,walk,consume,probe,nonvac,draftcmp,provuse,fixprobe}.lean`,
  `/tmp/audit-p3a/tools/sealcheck.py`; logs `/tmp/audit-p3a/{build,abi,axioms,walk,consume,probe2,nonvac,draftcmp,provuse,fixprobe,leanchecker,leanchecker_all}.{log,txt,out,full}`.
- Date: 2026-12-20.

## Verdicts

| Anchor | Source | Statement vs draft | Axioms | Kernel replay | Verdict |
|---|---|---|---|---|---|
| `HRT.inv_le_gramEig_gaussWin` | L884-L889 | MATCH (Expr `==`) | standard 3 | rc=0 | **PASS: PROVED** |
| `HRT.exists_gramEig_gaussWin_le` | L889-L892 | MATCH up to the `Fin.mk` proof argument (defeq) | standard 3 | rc=0 | **PASS: PROVED** |
| `HRT.effExceptionalSet_gaussWin_cover_volume` | L944-L949 | MATCH (Expr `==`) | standard 3 | rc=0 | **PASS: PROVED** (F1 must be fixed in the provider; it does not touch the sealed statement or its truth) |
| `HRT.exists_le_volume_effExceptionalSet_gaussWin` | L950, L960-L969 | MATCH (Expr `==`) | standard 3 | rc=0 | **PASS: PROVED** |

- No BLOCKER and no HIGH finding.
- One MEDIUM finding (F1): the provider of Theorem 4.3 uses the provider export
  `HRT.Provider.gramEig_le_sum_infDist_sq` of Lemma 2.2, not the sealed frozen export
  `HRT.gramEig_le_sum_infDist_sq`, while its docstring and the graph say it consumes the frozen
  one. The two have the identical type (Expr `==`) and the frozen anchor's value is exactly that
  provider term, so the mathematics and the seal are unaffected. The fix is a one-token change
  in a non-frozen file (checked to compile and to consume the frozen export); no re-seal is
  needed.
- Seal mechanics, hashes, ABI (45/45), build, guards, axioms (two independent methods), kernel
  replay (83/83 modules with declarations), statement fidelity (independent reconstructions,
  five-bin tables with 0 EXCESS, non-vacuity) and the mathematics of the proofs all check out.
- Every credit claim here assumes that no project code ran with intent to forge during the build in
  my worktree; the replay and the axiom scan were run by the same user on the same machine, not in
  an isolated sandbox (as in earlier audits).

`VERDICT: PASS (with F1 to be corrected; F1 is MEDIUM and non-blocking)`

## Findings

1. **MEDIUM (consumption, documentation).** Theorem 4.3's provider consumes Lemma 2.2's provider,
   not the sealed frozen Lemma 2.2.
   - `HRTLean/Provider/Thm43.lean:47` writes the unqualified `gramEig_le_sum_infDist_sq` inside
     `namespace HRT.Provider`. Because `HRTLean/Infra/GaussGram.lean:10` has
     `public import HRTLean.Provider.Lemma22`, the name resolves to
     `HRT.Provider.gramEig_le_sum_infDist_sq`, not `HRT.gramEig_le_sum_infDist_sq`.
   - Evidence (`/tmp/audit-p3a/consume.out`): the value of `HRT.Provider.card_le_of_gauss` uses
     `HRT.inv_le_gramEig_gaussWin` (frozen, correct) and `HRT.Provider.gramEig_le_sum_infDist_sq`
     (provider). The constant walk from `HRT.effExceptionalSet_gaussWin_cover_volume`
     (`/tmp/audit-p3a/walk.out`) reaches `HRT.Provider.gramEig_le_sum_infDist_sq` and never
     `HRT.gramEig_le_sum_infDist_sq`. The import of `HRTLean.Frozen.Lemma22` in
     `Provider/Thm43.lean:7` is therefore unused.
   - False claims: `HRTLean/Provider/Thm43.lean:16-18` ("Lemma 2.2 (the frozen
     `HRT.gramEig_le_sum_infDist_sq`)") and `graph/DEPGRAPH.md:1829` ("consumes the sealed frozen
     prop:gauss-eig.lower and lem:kyfan").
   - Why it is not a soundness problem: `type(HRT.gramEig_le_sum_infDist_sq) ==
     type(HRT.Provider.gramEig_le_sum_infDist_sq)` is `true` (Expr equality), and the frozen
     anchor's value is `HRT.Provider.gramEig_le_sum_infDist_sq v m hm V hV`. So the statement
     used is exactly the audited Lemma 2.2 statement, and the proof is the sealed one.
   - Why it still matters: the seal rule asks that the provider consume the intended frozen
     predecessors at term level; a dependency on a provider name is invisible to any check that
     tracks frozen exports, and the written record says the opposite of what the term does.
   - Whole-tree scan (`/tmp/audit-p3a/provuse.out`, all 24 theorem provider exports registered in the manifest):
     outside `HRTLean/Frozen/`, this is the only use of an anchor's provider export apart from
     the pre-existing Phase 1 uses of `HRT.Provider.tfShift_apply_ae` in `Infra/TFShift.lean`,
     `Infra/StftDecay.lean` and `Infra/Moyal.lean`. The Phase 2 providers (e.g. Theorem 4.10)
     consume frozen exports.
   - Fix (checked, `/tmp/audit-p3a/scratch/fixprobe.lean`): write
     `_root_.HRT.gramEig_le_sum_infDist_sq` at `Provider/Thm43.lean:47`. The copy of
     `card_le_of_gauss` with that change compiles and its term contains
     `HRT.gramEig_le_sum_infDist_sq` only. No frozen byte changes, so no re-seal is needed.
2. **LOW (manifest/graph metadata, pre-existing since the freeze).** The source range of
   `inv_le_gramEig_gaussWin_v1` is `884-888` (`manifest/frozen-anchors.json:2267`), and the graph
   node `prop:gauss-eig.lower` has `STATEMENT_SOURCE … @L884-L888` (`graph/DEPGRAPH.md:1633`).
   - The anchor also states the "in particular" bound, which is on L889.
   - The statement audit's table (`docs/audits/2026-12-19-phase3-statement-audit.md:17`) uses
     l.884–889.
   - The range is metadata; the frozen statement itself is correct.
3. **INFO (process).** The graph credits the four nodes before their audit.
   - `LEAN_STATUS: PROVED` is set in the seal commit for `prop:gauss-eig.lower`,
     `prop:gauss-eig.order`, `cor:gauss-measure.bound` and `cor:gauss-measure.sharp`.
   - `README.md:69-70` correctly says "Independent seal audits: pending".
   - This is the same practice as the Phase 2 seals. This audit's PASS makes it moot once
     recorded.
   - `cor:gauss-measure.bound` has `CONSTANT_SCOPE: none` (`graph/DEPGRAPH.md:1812`) although the
     theorem has ε₀(m) and C(d,m); the Lean statement enforces both by quantifier order.
4. **INFO.** Unused hypotheses (build warnings).
   - `hd : 1 ≤ d` in `HRTLean/Provider/Prop42Lower.lean:32`. It is a SOURCE premise (§4.1 "For
     d ≥ 1", ruling R2), not EXCESS. The bound holds without it, so the anchor is, if anything,
     stated more weakly than it could be, never more strongly.
   - `hc : 0 ≤ c` in `HRTLean/Infra/GaussSharp.lean:71` (helper only).
   - Neither makes anything vacuous.
5. **INFO (layering).** `HRTLean/Infra/GaussGram.lean:10-11` public-imports two sealed provider
   modules (`Provider.Lemma22`, `Provider.Prop46`) to use the helper lemmas
   `HRT.Provider.inner_sum_eigenvectorBasis_smul` and `HRT.Provider.exists_norm_sum_tfShift_sub`.
   - The guard allows it: quarantine applies only to DRAFT providers.
   - There is precedent: `Infra/TFShift.lean`, `Infra/StftDecay.lean` and `Infra/Moyal.lean` import
     `Provider.TfShiftApplyAe`.
   - Side effect: the public import puts every export of those provider modules in scope of all
     downstream code. This is what let F1 happen silently.
6. **INFO (pre-existing).** The `definition_closure` of all four anchors omits
   `HRTLean/Frozen/Defs/Character.lean`.
   - The statements reach `HRT.character` through `tfShift → modulation → character`.
   - The file is unchanged since 2ef5a52 and is protected by its own manifest entry, whose hash
     matches.
   - This is the same item as earlier audits.
7. **INFO (tooling).**
   - `lake env leanchecker HRTLean` (the root module) was killed for memory (rc=137, 15 GB box).
     The root file has only `import` lines and no declaration of its own, so the 83 per-module
     replays cover every project constant.
   - `lake env leanchecker --help` is not a help flag: it was also killed for memory. Do not run
     it.
   - The orchestrator's `stmt_check.py` does not run on Lean 4.37.1 (known from the Phase 2
     audit). Instead I compared elaborated types by `Expr` equality inside Lean.
8. **INFO (routes).** The route rows match the proofs (details in Evidence §6).
   - PR-15, PR-16 and PR-17 have the same text in the proposal commit 88d4981 and the seal commit
     0ead622. The only difference is the Status cell: `PROPOSED` → `RULED 2026-12-19`.
   - The approval (20:08 America/New_York, i.e. 01:08 UTC on 2026-12-20) falls after the proof
     commit cc5b7c3 (00:57 UTC) and before the seal 0ead622 (01:15 UTC).

## Evidence

### 1. Seal mechanics

- `git diff 2ef5a52 0ead622 -- HRTLean/Frozen/` changes exactly one line per audited file: the
  proof body `by sorry` becomes `by exact HRT.Provider.<name> <explicit binders in order>`.
  Independent recomputation (`/tmp/audit-p3a/tools/sealcheck.py`):

  | id | prefix = freeze | suffix = freeze | prefix/suffix sha256 = manifest | sealed body | lines / bytes (limit 3 / 240) |
  |---|---|---|---|---|---|
  | `inv_le_gramEig_gaussWin_v1` | yes | yes | yes / yes | `by exact HRT.Provider.inv_le_gramEig_gaussWin hd hδ Z hZ k` | 1 / 62 |
  | `exists_gramEig_gaussWin_le_v1` | yes | yes | yes / yes | `by exact HRT.Provider.exists_gramEig_gaussWin_le hk hkN` | 1 / 58 |
  | `effExceptionalSet_gaussWin_cover_volume_v1` | yes | yes | yes / yes | `by exact HRT.Provider.effExceptionalSet_gaussWin_cover_volume hm` | 1 / 67 |
  | `exists_le_volume_effExceptionalSet_gaussWin_v1` | yes | yes | yes / yes | `by exact HRT.Provider.exists_le_volume_effExceptionalSet_gaussWin hm` | 1 / 71 |

  The arguments are exactly the explicit binders in order (`hd hδ Z hZ k`; `hk hkN`; `hm`; `hm`).
- Manifest diff 2ef5a52..0ead622: only the five `"state": "DRAFT_SORRY"` → `"SEALED"` lines;
  `abi_sha256`, ranges, approvals and closures unchanged. All `definition_closure` hashes
  recomputed and matching; no file under `HRTLean/Frozen/Defs/`, `scripts/`, `source/`,
  `lakefile.toml`, `lean-toolchain` or `lake-manifest.json` changed in the range.
- Graph pin: `graph/DEPGRAPH.md` `FROZEN_MANIFEST … sha256:bd4dd513…ec86` equals
  `sha256sum manifest/frozen-anchors.json`.
- Guards at 0ead622: `check_frozen_anchors.py` → `FROZEN-ANCHOR GUARD OK`;
  `check_lean_modules.py` → `PASS (84 Lean files)`; `check_duplicate_names.py` → `PASSED (83 files)`;
  `proof_depgraph.py --check` → rc 0. (`--require-reviewed` fails on the pre-existing review gate,
  as in earlier audits.)
- ABI: `compute_abi.py manifest/frozen-anchors.json` (4 min 30 s, `/tmp/audit-p3a/abi.txt`):
  45/45 hashes equal the manifest, including `909faafe…` (Prop 4.2 lower), `fc6c68f8…` (order),
  `2c11f78a…` (Thm 4.3), `a12f06f4…` (sharpness).
- Build: `lake build HRTLean` in the worktree, `Build completed successfully (18615 jobs)`, no
  errors; warnings only deprecations, one unused simp argument and the unused binders of F4.

### 2. Axioms and kernel replay

- `#print axioms` (`/tmp/audit-p3a/axioms.out`): each of the four anchors, the four providers and
  the key lemmas `HRT.Gauss.inner_tfShift_gaussWin`, `HRT.Gauss.norm_sq_le_theta`,
  `HRT.le_gramEig_of_riesz_on`, `HRT.gramEig_le_of_bound_on`, `HRT.Gauss.gramEig_lineConf_le`,
  `HRT.Gauss.norm_sub_vz_sq_le`, `HRT.Gauss.finrank_polyV` depend on exactly
  `[propext, Classical.choice, Quot.sound]`.
- Independent constant walk (`/tmp/audit-p3a/scratch/walk.lean`, run with `lean --run`,
  `importModules … (loadExts := false)`, so no project code is elaborated or executed; it reads
  type and value of every reachable constant, including inductive constructors and recursors):

  | root | constants reached | axioms reached | `sorryAx` | project constants |
  |---|---|---|---|---|
  | `HRT.inv_le_gramEig_gaussWin` | 64094 | propext, Classical.choice, Quot.sound | no | 95 |
  | `HRT.exists_gramEig_gaussWin_le` | 64021 | same | no | 86 |
  | `HRT.effExceptionalSet_gaussWin_cover_volume` | 64505 | same | no | 115 |
  | `HRT.exists_le_volume_effExceptionalSet_gaussWin` | 52369 | same | no | 98 |

- Kernel replay: `lake env leanchecker <Module>` for every module of the project, one at a time
  (`/tmp/audit-p3a/leanchecker_all.log`): rc=0 for all 83 modules that contain declarations,
  including `Frozen.{Prop42Lower,Prop42Order,Thm43,Thm43Sharp,Lemma22,GramEigSpec,TfShiftApplyAe}`,
  `Provider.{Prop42Lower,Prop42Order,Thm43,Thm43Sharp,Lemma22,Prop46}` and
  `Infra.{GaussGram,GaussUpper,GaussSharp,Packing,TFShift}`. The root `HRTLean` (imports only) was
  killed for memory (F7). `--fresh` was not used.
- Static scan of the seven new Infra/Provider files: no `sorry`, `admit`, `axiom`, `native_decide`,
  `implemented_by`, `extern`, `unsafe`, `partial` (one hit is the docstring words "partial sums"),
  `opaque`, `set_option`, `macro`, `elab`, `syntax`, `initialize`, `#eval`, `instance` or
  attribute other than `@[expose]` on the section. The whole `HRTLean/` tree has none either
  (the only other hit is the docstring word "partial derivatives" in `NondegMatrix.lean`).

### 3. Statement identity

- Draft (`docs/approvals/2026-12-19-Phase3Draft.lean.txt` L90-L131, elaborated in a separate
  namespace against the frozen definitions), frozen and provider types
  (`/tmp/audit-p3a/draftcmp.out`):
  - `inv_le_gramEig_gaussWin`, `effExceptionalSet_gaussWin_cover_volume`,
    `exists_le_volume_effExceptionalSet_gaussWin`: draft `==` frozen `==` provider (Expr equality).
  - `exists_gramEig_gaussWin_le`: equal after erasing the proof argument of `Fin.mk` (the
    `⟨k - 1, by omega⟩` index, whose auxiliary proof lemma has a different name in each module);
    `isDefEq` true. This matches the freeze record.
- Elaborated types (`/tmp/audit-p3a/probe.lean`, `pp.coercions.types`): exponents are real
  divisions, `ε ^ (2 * (↑d : ℝ) / (↑m : ℝ))`, `(ε / ε₀) ^ (1 / (↑m : ℝ))`, `ε ^ (2 / (↑m : ℝ))`;
  `thetaGauss (↑k : ℕ) δ` with factor `(↑↑k + 1)`; `δ ^ (2 * ↑k)` (Monoid power).
  `volume` on `Phase d` is `measureSpaceOfInnerProductSpace` (Lebesgue measure on ℝ^{2d}); the
  metric is `WithLp.instProdMetricSpace 2` (Euclidean, R1).

### 4. Fidelity: independent reconstruction, five-bin tables, non-vacuity

Reconstructed from the source text and R13-R15, then closed by the exact frozen export
(`/tmp/audit-p3a/scratch/probe.lean`, all compile):
(eq:gauss-k) with `1/(k Θ_{k-1}(δ))` and `c(k)δ^{2k-2}` written with `2(k.val+1) − 2`;
(eq:gauss-order) both in existential form and in the printed infimum form
`sInf {λ_k(G(Z)) : Z δ-separated} ≤ Cδ^{2k−2}` (bounded below by `gramEig_spec`);
Theorem 4.3 with `effExceptionalSet` unfolded to `{z | infDist (π(z)g_d) V ≤ ε}`;
sharpness with the set unfolded likewise.

**4.1 `inv_le_gramEig_gaussWin`.** Source L884-L889; paper k = `k.val + 1`.

| # | binder | bin | citation |
|---|---|---|---|
| 1 | `{d : ℕ}` | TYPING | ℝ^d, §4.1 |
| 2 | `hd : 1 ≤ d` | SOURCE | L874 "For d ≥ 1"; R2 |
| 3 | `{N : ℕ}` | TYPING | N ≥ 1 is forced by `k : Fin N` (L885 "N ≥ 1") |
| 4 | `{δ : ℝ}` | TYPING | |
| 5 | `hδ : 0 < δ` | SOURCE | L885 "δ > 0" |
| 6 | `Z : Fin N → Phase d` | SOURCE | L885 Z = {z_1,…,z_N} ⊂ ℝ^{2d} |
| 7 | `hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)` | SOURCE | L885 δ-separated; R9 |
| 8 | `k : Fin N` | SOURCE | L885 "1 ≤ k ≤ N"; R7 indexing |
| 9 | `δ ≤ 1 →` (2nd conjunct) | SOURCE | L889 "for 0 < δ ≤ 1" |

SOURCE 6, TYPING 3, STANDING 0, RULED 0, EXCESS 0. Conclusion: `((k.val+1)Θ_{k.val}(δ))⁻¹ ≤ λ_{k.val+1}`
and `((k.val+1)Θ_{k.val}(1))⁻¹ δ^{2k.val} ≤ λ_{k.val+1}`, i.e. L887 and L889 exactly.
Non-vacuity (`nonvac.lean`): d = 1, N = 3, δ = 1/2, the collinear configuration, k = 3 — all
hypotheses discharged (`HRT.Gauss.dist_lineConf`).

**4.2 `exists_gramEig_gaussWin_le`.** Source L889-L892, R14(b).

| # | binder | bin | citation |
|---|---|---|---|
| 1 | `{N k : ℕ}` | TYPING | |
| 2 | `hk : 2 ≤ k` | SOURCE | L889 "for 2 ≤ k ≤ N" |
| 3 | `hkN : k ≤ N` | SOURCE | L889 |
| – | `∃ C > 0` before `∀ d` | conclusion | L889 "C = C(N,k)"; R14 |
| 4 | `∀ d, 1 ≤ d` | SOURCE | L874; R2 |
| 5 | `∀ δ, 0 < δ → δ ≤ 1` | SOURCE | L891 |
| – | `∃ Z` δ-separated with `λ_k ≤ Cδ^{2k−2}` | conclusion | L891, existential form R14 |

SOURCE 4, TYPING 1, EXCESS 0. Non-vacuity: N = k = 3 instance compiles.

**4.3 `effExceptionalSet_gaussWin_cover_volume`.** Source L944-L949, R15(a).

| # | binder | bin | citation |
|---|---|---|---|
| 1 | `{m : ℕ}` | TYPING | |
| 2 | `hm : 2 ≤ m` | SOURCE | L945 "m ≥ 2" |
| – | `∃ ε₀ > 0` before `∀ d` | conclusion | L945 "ε₀ = ε₀(m)"; R15 |
| 3 | `∀ d, 1 ≤ d` | SOURCE | L874; R2 |
| – | `∃ C > 0` after `d`, before `V` | conclusion | L945 "C = C(d,m)"; R15 |
| 4 | `∀ V : Submodule ℂ (L2 d)` | SOURCE | L945 "V ⊂ L²(ℝ^d) a subspace" |
| 5 | `FiniteDimensional ℂ V` | SOURCE | L945 "dimension at most m" (R4: finite-dimensional with finrank ≤ m) |
| 6 | `Module.finrank ℂ V ≤ m` | SOURCE | L945 |
| 7 | `∀ ε, 0 < ε → ε ≤ ε₀` | SOURCE | L945 |

SOURCE 6, TYPING 1, EXCESS 0. Conclusion: at most m closed balls (R9) of radius `(ε/ε₀)^{1/m}`,
and `|E_ε| ≤ Cε^{2d/m}`. ε₀ does not depend on d or V, C does not depend on V or ε — the
strongest reading of "ε₀(m)", "C(d,m)". Non-vacuity: m = 2, d = 1,
`V = span{g_1}` (finrank ≤ 2), ε = ε₀; and `0 ∈ E_{ε₀}(g_1, V)`, so the covered set is nonempty.
`volume` is an additive Haar measure with `0 < |B(0,1)| < ∞`.

**4.4 `exists_le_volume_effExceptionalSet_gaussWin`.** Source L949-L950, L960-L969, R15(b).

| # | binder | bin | citation |
|---|---|---|---|
| 1 | `{m : ℕ}` | TYPING | |
| 2 | `hm : 2 ≤ m` | SOURCE | L945 "m ≥ 2" |
| – | `∃ V`, finite-dimensional, `finrank = m`, `∃ c > 0, ∃ ε₁ > 0`, `∀ ε ∈ (0, ε₁]`, `c ε^{2/m} ≤ |E_ε(g_1,V)|` | conclusion | L949 "for d = 1, the exponent 2/m is sharp"; R15(b) |

SOURCE 1, TYPING 1, EXCESS 0. This form rules out any exponent a > 2/m in the bound of 4.3 for
d = 1 (c ε^{2/m} ≤ C ε^a fails as ε → 0). Non-vacuity: for m = 2 the conclusion gives
`0 < |E_{ε₁}(g_1, V)|`, so the bound is not satisfied by an empty or null set.

### 5. Consumption

Direct project constants in each provider's value (`/tmp/audit-p3a/consume.out`):

- `HRT.Provider.inv_le_gramEig_gaussWin`: `HRT.Gauss.inv_le_gramEig`, `HRT.Gauss.thetaGauss_le`,
  `HRT.Gauss.thetaGauss_pos`.
- `HRT.Provider.exists_gramEig_gaussWin_le`: `HRT.Gauss.lineConf`, `HRT.Gauss.dist_lineConf`,
  `HRT.Gauss.gramEig_lineConf_le`; C = `N * exp(π N²)`.
- `HRT.Provider.effExceptionalSet_gaussWin_cover_volume`: `HRT.Provider.card_le_of_gauss`,
  `HRT.exists_finset_cover_of_separated_card_le`, `HRT.volume_biUnion_closedBall_le`,
  `HRT.Gauss.thetaGauss_le`, `HRT.Gauss.thetaGauss_pos`.
  - `HRT.Provider.card_le_of_gauss` uses the frozen `HRT.inv_le_gramEig_gaussWin` (correct).
  - It uses the provider `HRT.Provider.gramEig_le_sum_infDist_sq` instead of the frozen Lemma 2.2
    (F1).
  - Its extra premise `hβ` is discharged at the single call site.
- `HRT.Provider.exists_le_volume_effExceptionalSet_gaussWin`: `HRT.Gauss.polyV`,
  `HRT.Gauss.finrank_polyV`, `HRT.Gauss.vz`, `HRT.Gauss.vz_mem`, `HRT.Gauss.norm_sub_vz_sq_le`,
  `HRT.Gauss.sharpK(_pos)`, `HRT.finrank_phase`.

There is no hidden strengthening of hypotheses and no weakening of conclusions: every provider's type
equals the frozen type (§3).

### 6. Mathematics of the key lemmas (statement vs docstring vs route row)

- `HRT.Gauss.inner_tfShift_gaussWin` (GaussGram.lean:115). Lean:
  `⟪π(z)g_d, π(w)g_d⟫ = conj(u(z)) u(w) exp(−(π/2)(|z|²+|w|²) + π ∑_l conj(Z_l) W_l)`,
  `u(z) = e^{iπ a·b}`, `Z = a + ib`.
  - Lean's inner product is conjugate-linear in the first slot, so this is the paper's
    `⟨π(w)g_d, π(z)g_d⟩` exactly as PR-15 writes it.
  - Sanity check: z = w gives `|u|² e^{−π|z|²+π|Z|²} = 1`.
  - It is proved from Mathlib's Gaussian integral `integral_cexp_neg_mul_sum_add`. MATCH.
- `HRT.Gauss.norm_sq_le_theta` (GaussGram.lean:287). Hypotheses: `W i = 0`, `δ² ≤ |W_j|²` for
  j ≠ i, and `Q = ∑ conj(c_i) c_j e^{π⟨W_i,W_j⟩}`. Conclusion: `|c_i|² ≤ Θ_{N−1}(δ) Q`.
  - The argument:
    - `c_i = ∑_j c_j p_i(W_j)` with `p_i = ∏_{k≠i}(1 − ⟨W_k,·⟩/|W_k|²)` (`coeff_eq_sum`);
    - expansion over subsets S of the other indices and over multi-indices κ : S → Fin d into
      moments (`coeff_eq_sum_mom`);
    - `∑_κ |tcoef|² = ∏_{t∈S} |W_t|^{−2} ≤ δ^{−2|S|}`;
    - `∑_κ |mom|² = M_{|S|}`;
    - `|c_i| ≤ ∑_n C(N−1,n) δ^{−n} √M_n`;
    - Cauchy–Schwarz with weights `n!/π^n` gives `√Θ_{N−1}(δ) · √(∑ π^n/n! M_n)`;
    - `∑ π^n/n! M_n ≤ Q` (`sum_le_of_eq_exp`, partial sums of the exponential series).
  - I re-derived each step. The constant is exactly the source's Θ_{N−1}(δ). MATCH with PR-15.
- `HRT.Gauss.norm_sq_coeff_le` and `riesz_gauss`. Translation `z_j ↦ z_j − z_i` uses the sealed
  helper `HRT.Provider.exists_norm_sum_tfShift_sub` (`|c'_j| = |c_j|`, same norm). The result is
  `|c_i|² ≤ Θ_{N−1}(δ)‖∑ c_j π(z_j) g_d‖²`; summing over i gives `(NΘ_{N−1}(δ))⁻¹ ∑|c_j|² ≤ ‖F‖²`.
- `HRT.le_gramEig_of_riesz_on` (GaussGram.lean:369). A Riesz bound η on the coefficient vectors
  supported on a set S with `|S| = k+1` gives `η ≤ gramEig v k = λ_{k+1}`.
  - Proof: a nonzero X supported on S and orthogonal to the top k eigenvectors exists, by
    dimension count `k + (N − k − 1) < N`. Then `‖∑ X_j v_j‖² = ∑|α_l|² λ_l ≤ λ_{k+1}∑|α_l|²`.
  - This is the half of the Poincaré separation theorem that the source uses (L926). The docstring
    is accurate.
- `HRT.Gauss.inv_le_gramEig` (GaussGram.lean:546). It uses S = the first k+1 indices and the
  Riesz bound of the (k+1)-point sub-configuration, which gives `((k+1)Θ_k(δ))⁻¹ ≤ λ_{k+1}`.
  This is (eq:gauss-k).
- `HRT.Gauss.thetaGauss_le`: `Θ_k(δ) ≤ δ^{−2k}Θ_k(1)` for 0 < δ ≤ 1, term by term. This is the
  source's L882 remark.
- `HRT.gramEig_le_of_bound_on` (GaussUpper.lean:30). If `‖∑c_j v_j‖² ≤ η∑|c_j|²` on `ker Φ`, with
  `Φ : ℂ^N → ℂ^ι` and `|ι| ≤ k`, then `gramEig v k = λ_{k+1} ≤ η`.
  - Proof: a nonzero X exists in `ker Φ`, orthogonal to the eigenvectors of index > k, by
    dimension count `|ι| + (N − 1 − k) < N`.
  - This is the upper half of Courant–Fischer. The docstring is accurate.
- `HRT.Gauss.gramEig_lineConf_le` (GaussUpper.lean:214). For `z_j = (jδe_1, 0)`, 1 ≤ k ≤ N and
  0 < δ ≤ 1, it proves `λ_k ≤ N e^{πN²} δ^{2k−2}`.
  - Φ records the moments `∑_j c_j u(z_j)e^{−π|z_j|²/2}(jδ)^n` for n < k−1.
  - On ker Φ, every moment of order n < k−1 vanishes. For κ not constant at e_1 a coordinate
    factor is 0; for κ constant at e_1 it is Φ.
  - The other moments are bounded by `M_n ≤ A ∑_j |z_j|^{2n} ≤ A N (N²)^n δ^{2k−2}`, using
    δ^{2n} ≤ δ^{2k−2} for n ≥ k−1 and δ ≤ 1. Here `A = ∑|d_j|² ≤ ∑|c_j|²`.
  - Summing the exponential series gives the constant `N e^{πN²}`.
  - This matches PR-16 word for word. The constant differs from the source's
    π^{k−1}/(k−1)!·∑j^{2k−2}, as the row says. C does not depend on d, so "C before d" holds.
- `HRT.Gauss.norm_sub_vz_sq_le` (GaussSharp.lean:235). `‖π(z)g_1 − v_z‖² ≤ (2π|z|)^{2m} K` for
  |z| ≤ 1, with v_z ∈ V_m.
  - From `tfShift_gaussWin_one_ae`: π(z)g_1 = e^{−πa²} e^{2π(a+ib)t} g_1 a.e. I checked it by
    hand: e^{−π(t−a)²} = e^{−πt²} e^{2πat} e^{−πa²}.
  - Mathlib's `Complex.norm_exp_sub_sum_le_norm_mul_exp` bounds the Taylor remainder by
    |u|^m e^{|u|}.
  - The explicit integrable dominating function is `domF` (`integrable_dom`).
  - MATCH with PR-17.
- `HRT.Gauss.finrank_polyV` (GaussSharp.lean:186). `dim span{t^ℓ g_1 : ℓ < m} = m`, by linear
  independence: a polynomial that vanishes a.e. on ℝ has infinitely many roots, so it is 0. The
  claim in PR-17 that this is the Hermite span V_m is true: h_n is a degree-n polynomial times
  e^{−πx²}.
- Provider of Theorem 4.3 against the source (L952-L958):
  - ε₀ = (2(m+1)²Θ_m(1))^{−1/2} and δ = (ε/ε₀)^{1/m} ∈ (0,1].
  - Θ_m(δ) ≤ δ^{−2m}Θ_m(1) = (ε₀/ε)²Θ_m(1) gives ((m+1)Θ_m(δ))⁻¹ ≥ 2(m+1)ε².
  - Lemma 2.2 gives λ_{m+1} ≤ ∑ dist² ≤ (m+1)ε², a contradiction since ε > 0.
  - A maximal δ-separated subset then has ≤ m points, and its closed δ-balls cover E_ε.
  - Volume: m·|B(0,1)|·δ^{2d} = m|B(0,1)|ε₀^{−2d/m}ε^{2d/m}.
  - This is the printed route with no route row needed, except for the F1 naming defect.
- Provider of the sharpness part: V = `polyV m`, ε₁ = √K, ρ = (ε/√K)^{1/m}/(2π) ≤ 1, and
  `closedBall 0 ρ ⊆ E_ε`, so `|E_ε| ≥ ρ²|B(0,1)| = c ε^{2/m}`. This matches PR-17.

## Commands (from `/tmp/audit-p3a/wt` unless noted)

```
git worktree add /tmp/audit-p3a/wt 0ead622   # from /home/user/HRTLean; .lake/packages symlinked
lake build HRTLean                            # Build completed successfully (18615 jobs)
python3 scripts/check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json  # OK
python3 scripts/check_lean_modules.py --root .                                            # PASS
python3 scripts/check_duplicate_names.py --root . --library HRTLean                       # PASSED
python3 scripts/proof_depgraph.py --db graph/DEPGRAPH.md --check                          # rc 0
python3 scripts/compute_abi.py manifest/frozen-anchors.json                               # 45/45 match
python3 /tmp/audit-p3a/tools/sealcheck.py                                                 # §1 table
lake env lean /tmp/audit-p3a/scratch/axioms.lean                                          # §2
lake env lean --run /tmp/audit-p3a/scratch/walk.lean                                      # §2
lake env lean --run /tmp/audit-p3a/scratch/consume.lean                                   # §5, F1
lake env lean --run /tmp/audit-p3a/scratch/provuse.lean                                   # F1 scan
lake env lean /tmp/audit-p3a/scratch/{probe,nonvac,draftcmp,fixprobe}.lean                # §3, §4, F1 fix
lake env leanchecker <Module>    # each of the 84 modules, sequentially                   # §2
git worktree remove --force /tmp/audit-p3a/wt                                             # from /home/user/HRTLean
```

## Resolutions (orchestrator, after the audit)

- F1 (MEDIUM): fixed. `HRTLean/Provider/Thm43.lean` now calls
  `_root_.HRT.gramEig_le_sum_infDist_sq`, the sealed frozen Lemma 2.2. Only the provider changed;
  no frozen file, manifest hash or ABI changed, and the build, guards and `#print axioms` (three
  standard axioms) were rerun.
- F2 (LOW): fixed. The manifest source range of `inv_le_gramEig_gaussWin_v1` and the graph's
  `STATEMENT_SOURCE` for `prop:gauss-eig.lower` are now L884-L889; the graph pin was updated.
- F3 (INFO): `CONSTANT_SCOPE` of `cor:gauss-measure.bound` now states that ε₀ depends on m only
  and C on d and m. The PROVED-before-audit practice is unchanged (as in Phases 1 and 2).
- F4 to F8 (INFO): no change. The unused `hd` is a source premise in the frozen statement.
