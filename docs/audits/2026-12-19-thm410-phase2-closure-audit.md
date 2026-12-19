# Seal audit: Theorem 4.10 (Theorem B), and Phase 2 closure check

- Manifest id: `effExceptionalSet_cover_volume_v1` (`HRT.effExceptionalSet_cover_volume`,
  `HRTLean/Frozen/Thm410.lean`). Provider `HRT.Provider.effExceptionalSet_cover_volume`
  (`HRTLean/Provider/Thm410.lean`). New helper `HRT.gramBeta_one_mul_pow_le`
  (`HRTLean/Infra/GramBeta.lean:57-85`).
- Source: `cor:measure` (`source/arxiv_version.tex` L1134-L1139, proof L1141-L1164) and Theorem B
  (L179-L184), which is the case κ = 1/2 (ruling R12 / ledger S-2). Source sha256
  `365cb4a3…dc18` equals the manifest revision and `source/SHA256SUMS`.
- Seal commit: aa156e8 (parent 3d3a861).
- Auditor: independent reviewer agent with a refute-first brief. It did not write any of the
  audited code. It worked in its own worktree `/tmp/audit410/wt` at aa156e8 (sharing only
  `.lake/packages`) and a trusted-base worktree `/tmp/audit410/base` at 3d3a861, and changed no
  file in `/home/user/HRTLean`. The repository and all nine package checkouts were clean
  afterwards. Scratch files: `/tmp/audit410/scratch/{axioms,walk,probe410,vol,nonvac,consume,
  types,prop41,refs,draft410}.lean`, `/tmp/audit410/tools/hashes.py`, logs
  `/tmp/audit410/{build.log,abi.txt,axioms.out,walk.out,leanchecker.log}`.
- Date: 2026-12-19.

## Verdicts

- **Part 1 (seal audit of Theorem 4.10 = Theorem B): PASS.** No BLOCKER, HIGH or MEDIUM
  finding. The seal mechanics, hashes, ABI (36/36), build, guards, axioms, kernel replay,
  statement fidelity (independent reconstruction, five-bin table with 0 EXCESS, non-vacuity) and
  the mathematics of the proof all check out.
- **Part 2 (Phase 2 closure check): PASS**, with LOW documentation and process items.
  - All 36 anchors are SEALED.
  - `HRTLean/` has no `sorry`, `admit`, axiom, `native_decide`, `implemented_by`, `extern`,
    `unsafe`, `partial`, `@[csimp]` or metaprogramming.
  - All 36 exports use exactly `propext`, `Classical.choice` and `Quot.sound`. I checked this
    with `#print axioms` and with an independent constant walk run in a process that does not
    elaborate project code.
  - Kernel replay gives rc=0 on 64/64 modules.
  - The README, the graph and the manifest agree.
  - One condition: three anchors sealed at freeze time (`gramEig_spec`, `gramEig_unique`,
    `decayRadius_lt_top`) had no dedicated seal audit after the freeze. This report performs
    those checks (finding 8). The requirement "every anchor has a recorded independent seal
    audit" is met once this report is recorded under `docs/audits/`.
- The route rulings PR-12, PR-13 and PR-14 are pending author approval. This is a process
  status, not a defect (finding 9).

## Findings

### Part 1 (Theorem 4.10)

1. **INFO (tooling).** The orchestrator's statement checker cannot run on this toolchain.
   - The bundled `lean-orchestrator/scripts/stmt_check.py` driver does not compile on Lean
     4.37.1: `StmtCheckDriver.lean:133: Invalid field toList … ImportedConsts`. The run therefore
     ended `STMT_CHECK: FAIL (2)` with "driver exit 1" before it compared anything.
   - This is a defect of the external tool, not of the repository.
   - In its place I used:
     - elaborated-type `Expr` equality: approved draft == frozen == provider, all `true`;
     - an independent reconstruction closed by the exact frozen export;
     - the independent constant walk.
2. **INFO (process).** The graph credits Theorem 4.10 before its audit.
   - `graph/DEPGRAPH.md:1469` already has `LEAN_STATUS: PROVED` for `cor:measure` in the seal
     commit, before any independent audit.
   - `README.md:42` correctly says "independent seal audit pending".
   - The orchestrator rule is to mark a node PROVED only when all checks, including the
     independent audit, pass.
   - The Thm 3.3 / Cor 4.9 seal (7882950) followed the same practice. This PASS makes the point
     moot here.
3. **INFO (documentation).** `HRTLean/Infra/GramBeta.lean:9` says the module is "Used by the
   providers of Theorem 3.3 and Corollary 4.9". The provider of Theorem 4.10 now uses it too
   (`gramBeta_pos`, `gramBeta_one_mul_pow_le`).
4. **INFO (pre-existing, outside the seal diff).** The `definition_closure` of
   `effExceptionalSet_cover_volume_v1` omits `HRTLean/Frozen/Defs/Character.lean`, as do all
   Phase 2 anchors.
   - The statement reaches `HRT.character` through `tfShift → modulation → Infra.Character`.
   - That file is still protected by `character_v1`'s own `full_file_sha256`, which matches.
   - This is the same open item as earlier audits: Prop 4.6 finding 5, Prop 4.8 finding 6,
     Thm 3.3/Cor 4.9 finding 6.
5. **INFO.** Theorem 4.10 follows the printed route, so it needs no new route row:
   - β(δ) ≥ β(1)δ^{2m²};
   - ε₀ = (b/(4N))^{1/2} and δ = (ε/ε₀)^{1/m²};
   - the contradiction through (eq:dist-sum);
   - the maximal δ-separated set;
   - m²·|B(0,1)|·δ^{2d}.

   It consumes the sealed frozen Cor 4.9(1) at term level. That proof uses PR-13 and PR-14,
   whose rulings are pending (finding 9).

### Part 2 (Phase 2 closure)

6. **LOW (documentation).** Two README lines are out of date.
   - `README.md:29` still reads "### Phase 2 (stability, Theorem B): frozen 2026-12-19, proofs in
     progress". At aa156e8 all 36 anchors are sealed.
   - `README.md:42` ("independent seal audit pending") should be updated once this audit is
     recorded.
7. **LOW (process, documentation).** `README.md:33-34` show `gramEig_spec`/`gramEig_unique` and
   `decayRadius_lt_top` as "PROVED (sealed)", without the "independent seal audit PASS" that the
   other rows carry. This is accurate for what was recorded until now (see finding 8).
8. **LOW (process).** Three Phase 2 anchors were sealed at freeze (14bfec3) and have no dedicated
   independent seal audit recorded under `docs/audits/`: `gramEig_spec_v1`, `gramEig_unique_v1`
   and `decayRadius_lt_top_v1`.
   - Their only independent review is the pre-freeze statement audit
     (`docs/audits/2026-12-19-phase2-statement-audit.md:21,35,38`).
   - The reviewer of that audit wrote `gramEig_unique`'s statement and proof (l.7, l.108-114),
     so that review is not independent of the declaration's author.
   - This audit performed the seal checks for all three. No defect was found:
     - The frozen bodies are `by exact HRT.Provider.gramEig_spec v`, `… gramEig_unique v μ hμ
       hchar` and `… decayRadius_lt_top f hf ht0 ht1`: the explicit binders, in order.
     - The provider proofs are verbatim the approved draft's proofs (whitespace and `HRT.`
       qualification aside).
     - Provider type `==` frozen type.
     - Axioms are the standard three. The modules replay with rc=0.
     - Source fidelity:
       - λ₁ ≥ … ≥ λ_N ≥ 0 at L321-L323. The spec gives Antitone, ≥ 0 and the charpoly
         splitting over the values. The uniqueness statement says the nonincreasing tuple is
         unique. It is non-vacuous, since `gramEig v` satisfies its premises by `gramEig_spec`.
       - L825-L829: the set {w : |V_ff(w)| ≥ t} is nonempty and compact, and R_f(t) < ∞, for
         ‖f‖ = 1 and 0 < t ≤ 1.
   - `tfShift_apply_ae_v1` is covered by the Phase 1 closure audit
     (`docs/audits/2026-12-19-cor36-phase1-seal-audit.md:49`).
9. **INFO (process status, expected).** Route rulings PR-12, PR-13 and PR-14 are pending
   (`docs/DEVIATIONS.md:48-50`, "ROUTE (statement unchanged), ruling pending").
   - `README.md:47` reflects this ("rulings on PR-12 to PR-14 are pending").
   - The graph does not record ruling status for any route row, ruled or not; it links the
     ledger rows (`external:HRTLean-DEVIATIONS#PR-n`).
   - Credited nodes whose Lean proofs use a pending route:
     - `prop:counting-covering` (PR-12);
     - `thm:gram-projections` (PR-14);
     - `cor:quant.dist-sum` (PR-13, and PR-14 through Thm 3.3);
     - `cor:quant.in-particular` and `cor:measure` (through Cor 4.9(1)).
   - No frozen statement is affected.
10. **INFO (pre-existing).** The graph topology was never independently reviewed.
    - All 52 nodes have `TOPOLOGY_STATUS: PROPOSED` and `REVIEWER: -`.
    - `GLOBAL_REVIEWER: -` and `GLOBAL_REVIEW_REF: -` (`graph/DEPGRAPH.md:11-12`).
    - `proof_depgraph.py … --require-reviewed` exits 1 with 54 review-gate diagnostics.
    - The Phase 1 closure audit (finding 10) recorded the same.
    - This does not affect the sealed statements or their proofs. It is a gap only in the
      evidence that the graph covers every source step.
11. **INFO.** NOT_STARTED and PARTIAL nodes, and whether they matter:
    - `sec2.1#weyl` is PARTIAL: the Weyl-shift ρ relation is not formalized.
      - All 10 incoming edges (`graph/DEPGRAPH.md:64,170,198,308,338,651,815,1064,1205,1324`)
        use only the π composition and commutation laws.
      - Those laws are proved as `HRT.tfShift_comm` and `HRT.tfShift_tfShift`; both exist.
      - ρ is used in the source only in §5 (L901 onward), which is Phase 3.
    - `thm:gram-projections#hs`, `prop:hrt-equiv#blocks` and `prop:counting-covering#blocks` are
      NOT_STARTED.
      - Each is an alternative source route (`ROUTE_FOR`).
      - Its sibling Lean route (`#moyal`, or `#riesz` for the other two) is
        PROVED_HELPER_BY_ROUTE.
    - No credited node depends on any of these in a way that matters.
12. **INFO (tooling).** `scripts/compute_abi.py:4-5` hashes only the elaborated type of each
    export.
    - So `HRT.Rd` and `HRT.Phase` share the ABI hash `863d3181…`.
    - Definition bodies are pinned by `full_file_sha256`. I recomputed all of them; every one
      matches.
13. **INFO.** Two theorem anchors have no graph node of their own: `tfShift_apply_ae_v1` (the π(z)
    characterization) and `gramEig_unique_v1`, which is named in the `LEAN_REF` of
    `sec2.3#gram-eig`. Both are acceptable.
14. **INFO.** Verdict lines in `docs/audits/` use several formats. Only
    `2026-12-19-thm33-cor49-seal-audit.md` ends with a fixed `VERDICT: PASS` line. The
    orchestrator's `references/audits.md` warns that a strict parser drops the others.
15. **INFO.** `HRTLean/Infra/TFShift.lean:116` contains
    `local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩`. It is a true fact with
    local scope, so it is harmless. It is the only `instance` in `HRTLean/`.
16. **INFO (tooling).** The graph linter does not compare a frozen node's `LEAN_STATUS` with the
    manifest state. A mutation that set a PROVED frozen node to NOT_STARTED still exited 0. I
    checked the agreement by hand (Evidence 10).

## Evidence

### 1. Seal diff, hashes, manifest
- `git diff --stat 3d3a861 aa156e8` touches 7 files:
  - `HRTLean.lean` (+2 imports: `Frozen.Thm410` and `Provider.Thm410`);
  - `HRTLean/Frozen/Thm410.lean` (1 line);
  - `HRTLean/Infra/GramBeta.lean` (+30, the new lemma);
  - `HRTLean/Provider/Thm410.lean` (+123);
  - `README.md` (1 row);
  - `graph/DEPGRAPH.md` (the pin and the two nodes `cor:measure#beta` and `cor:measure`);
  - `manifest/frozen-anchors.json` (1 line, `"state": "DRAFT_SORRY"` → `"SEALED"`).

  Nothing changed in `scripts/`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`,
  `source/` or `HRTLean/Frozen/Defs/`.
- Frozen body (`Thm410.lean:37`):
  `by exact HRT.Provider.effExceptionalSet_cover_volume hd hm hr hκ0 hκ1`.
  - The explicit binders are `hd hm hr hκ0 hκ1`, in order; `{d}`, `{m}`, `{r κ}` are implicit.
  - The body is 1 line, within `seal_limits` (3 lines / 240 bytes).
- `git log -- HRTLean/Frozen/Thm410.lean`: only 14bfec3 (freeze) and aa156e8. `git log -S` shows
  that the prefix hash `4ed81aa9…` and the ABI hash `d8553681…` were introduced at 14bfec3 and
  never changed.
- Independent recomputation from git blobs (`/tmp/audit410/tools/hashes.py`, same split as the
  guard):
  - 3d3a861: 36 ok / 0 bad (35 SEALED, 1 DRAFT_SORRY). The Thm410 body is `by sorry`.
  - aa156e8: 36 ok / 0 bad (36 SEALED).
  - Prefix, suffix, `full_file_sha256` and every `definition_closure` hash match. The prefix is
    the same in both commits.
- The manifest sha256 at aa156e8 is `f76827b4…52bd9`. It equals the `FROZEN_MANIFEST` pin at
  `graph/DEPGRAPH.md:10`; the parent's pin was `88ecf2ba…0094`.
- `HRTLean.lean` imports all 64 modules under `HRTLean/` (`comm` of the file list against the
  import list is empty). The root file contains only imports.
- Manifest entry:
  - `implementation` = `HRTLean.Provider.Thm410` / `HRT.Provider.effExceptionalSet_cover_volume`;
  - `split_policy` NOT_SPLIT;
  - `draft_allowlist` empty;
  - `source.range` `1134-1139,179-184`;
  - `manifest_state` `AUTHOR_APPROVED`.

### 2. Guards (worktree, aa156e8)
| Command | Output | rc |
|---|---|---|
| `check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json` | `FROZEN-ANCHOR GUARD OK` | 0 |
| `check_lean_modules.py` | `PASS (65 Lean files, 0 comparator configurations)` | 0 |
| `check_duplicate_names.py --root .` | `PASSED (65 files)` | 0 |
| `proof_depgraph.py --db graph/DEPGRAPH.md --source-root . --check --require-all-reachable` | silent | 0 |

Mutations, each restored with `git checkout` afterwards:

| Mutation | Result |
|---|---|
| Seal body without `hκ1` | GUARD FAILED rc=1 (body must be the exact assembly) |
| `by simpa using …` body | GUARD FAILED rc=1 |
| Binders swapped (`hκ1 hκ0`) | GUARD FAILED rc=1 |
| Extra binder in the frozen prefix | GUARD FAILED rc=1 (prefix hash drift) |
| Manifest state set back to DRAFT_SORRY | GUARD FAILED rc=1 |
| A `sorry` in `Provider/Thm410.lean` | GUARD FAILED rc=1 (unauthorized `sorry`) |
| Provider imports `Frozen.Thm410` | GUARD FAILED rc=1 (reverse import) |
| Graph with the parent's manifest pin | linter rc=1 |
| PROVED frozen node → NOT_STARTED in the graph | linter rc=0 (finding 16) |

### 3. Build
- `lake build` in the fresh worktree exited with rc=0: `Build completed successfully (18577
  jobs)`, 1m34s.
- All 65 project modules were compiled from source, with **no warnings** and no `sorry` warning.
- No line in the new code is longer than 100 characters (counted in characters).

### 4. ABI
- `python3 scripts/compute_abi.py manifest/frozen-anchors.json > /tmp/audit410/abi.txt` took
  3m30s, rc=0, and printed 36 lines.
- **36/36** match the manifest `abi_sha256` by export name. For example,
  `HRT.effExceptionalSet_cover_volume` gives `d8553681…c4a9b1`.

### 5. Axioms
- `#print axioms` (`scratch/axioms.lean`, `import HRTLean`) was run on 59 constants: the 36
  exports, the 18 provider exports, `HRT.gramBeta_one_mul_pow_le`,
  `HRT.Provider.card_le_of_gramBeta` and the three Packing lemmas. All 59 give
  `[propext, Classical.choice, Quot.sound]`.
- Independent walk (`scratch/walk.lean`, run with `lake env lean --run`):
  - The file imports only `Lean`. It loads the environment with
    `importModules #[HRTLean] (loadExts := false)`, so no project initializer or syntax runs.
  - It walks types, values (`thmInfo`, `defnInfo`, `opaqueInfo`), constructors, inductive
    families and recursor rules.
  - It flags non-safe definitions, unsafe or partial constants and missing constants.
  - Results:
    - Every one of the 36 roots has exactly `propext, Classical.choice, Quot.sound`, no flags
      and no missing constants.
    - `HRT.effExceptionalSet_cover_volume` has a closure of 61253 constants, 219 of them `HRT.*`.
    - The whole loaded environment (833352 constants) has **no axiom, unsafe or partial
      constant declared in any `HRTLean` module**.

### 6. Kernel replay
- `lake env leanchecker <Module>` (never `--fresh`) was run for every one of the 64 modules
  under `HRTLean/`. Result: **rc=0 on 64/64**, 342 s sequentially
  (`/tmp/audit410/leanchecker.log`).
- This includes the 35-module import closure of `HRTLean.Frozen.Thm410`:
  - Frozen: Thm410, Cor49Ineq, Thm33, Lemma22, GramEigSpec, and 14 Defs;
  - Infra: Character, ExpSum, Gabor, GramBeta, Moyal, Packing, StftDecay, TFShift;
  - Provider: Thm410, Cor49Ineq, Thm33, Lemma22, GramEigSpec, Prop46, Thm47, TfShiftApplyAe.
- `leanchecker -v HRTLean.Provider.Thm410` prints `replaying HRTLean.Provider.Thm410`, rc=0.
- Control: a nonexistent module gives rc=1 ("Could not find any oleans").
- The root `HRTLean.lean` holds only imports, so it was not replayed separately. Replaying it
  would make `leanchecker` treat the name as a prefix and check the whole library.

### 7. Statement fidelity (Thm 4.10 = `cor:measure` L1134-L1139; Theorem B L179-L184; rulings R2, R9, R11, R12)

Independent reconstruction from the raw TeX:
- **Premises.**
  - κ and r satisfy (eq:radius) (L1135). This refers to Thm 3.3 (L395-L399): f ∈ L², ‖f‖ = 1,
    0 < κ < 1, r > 0, and |V_ff(w)| ≥ κ for |w| ≤ r.
  - V ⊂ L²(ℝ^d) has dimension at most m, with m ≥ 2.
- **Quantifiers.** There exist ε₀ = ε₀(d,m,r,κ) > 0 and C = C(d,m,r,κ) > 0; then for
  0 < ε ≤ ε₀ the conclusions hold.
  - The constants depend only on (d,m,r,κ). R11 encodes this as ∃ε₀ ∃C before ∀f ∀V ∀ε.
- **Conclusion.**
  - E_ε(f,V) = {z : dist(π(z)f, V) ≤ ε} (L133, L818) is covered by at most m² balls of radius
    (ε/ε₀)^{1/m²}. Balls are closed (L245, R9).
  - |E_ε(f,V)| ≤ Cε^{2d/m²}, with Lebesgue measure (L246).
- **Theorem B.** It is the same statement with κ = 1/2 and "Fix d ≥ 1"; then ε₀ = ε₀(d,m,r) and
  C = C(d,m,r).

Lean checks (`scratch/probe410.lean`, `scratch/vol.lean`, `scratch/nonvac.lean`, all compiled):
- **P1.** My own transcription is closed by exactly `HRT.effExceptionalSet_cover_volume hd hm hr
  hκ0 hκ1`. It uses `0 < ε₀ ∧ …`, the set written out as
  `{z | infDist (tfShift z f) V ≤ ε}`, `(1:ℝ)/((m:ℝ)^2)` and `(2*(d:ℝ))/((m:ℝ)^2)`.
- **P2.** Theorem B at κ = 1/2 is closed by the frozen export with `(by norm_num) (by norm_num)`.
- **P3.** I elaborated the approved draft text (`docs/approvals/2026-12-19-Phase2Draft.lean.txt:235-243`)
  in a separate namespace. Its type is `==` the frozen type, and the provider type is `==` the
  frozen type.
- **Elaborated statement** (with `pp.numericTypes`):
  - the radius is `(ε / ε₀) ^ ((1:ℝ) / (↑m:ℝ) ^ (2:ℕ))`;
  - the exponent is `ε ^ ((2:ℝ) * (↑d:ℝ) / (↑m:ℝ) ^ (2:ℕ))`, real division with no ℕ division;
  - the count is `s.card ≤ m ^ 2` in ℕ;
  - the balls are `Metric.closedBall`.
- **P4 (measure).** `volume : Measure (Phase d)` is `measureSpaceOfInnerProductSpace` on
  `WithLp 2 (Rd d × Rd d)`, an additive Haar measure. A sorry-free proof gives
  `volume (ball (0 : Phase 1) 1) = ENNReal.ofReal π`, the Lebesgue value in ℝ². On a set,
  `volume` is the outer measure; E_ε is closed in any case.
- **P5 (non-vacuity).** For d = 1, a sorry-free proof constructs:
  - a unit f (normalized `indicatorConstLp` of a ball);
  - r > 0 with ‖stft f f w‖ ≥ 1/2 for ‖w‖ ≤ r, so Theorem B's premises hold;
  - V = span{f} with finrank ≤ 2;
  - `0 ∈ effExceptionalSet f V ε` for every ε > 0.

  So the premises are jointly satisfiable and the covering conclusion is non-trivial.

Five-bin table (expanded through `effExceptionalSet`, `stft`, `tfShift`, `L2`, `Phase`, `Rd`):

| Binder (in order) | Bin | Source / ruling |
|---|---|---|
| `{d : ℕ}` | TYPING | ℝ^d |
| `hd : 1 ≤ d` | RULED | R2 / D-2; Theorem B "Fix d ≥ 1" (L180) |
| `{m : ℕ}` | SOURCE | L1135 |
| `hm : 2 ≤ m` | SOURCE | L1135 "m ≥ 2" |
| `{r κ : ℝ}` | SOURCE | (eq:radius) L396-L399 |
| `hr : 0 < r` | SOURCE | L396 "choose r > 0" |
| `hκ0 : 0 < κ` | SOURCE | L396 |
| `hκ1 : κ < 1` | SOURCE | L396 |
| `∃ ε₀ > 0, ∃ C > 0` (before f, V) | SOURCE + RULED | L1136; order R11 / D-11 |
| `∀ f : L2 d` | SOURCE | L396 (f of (eq:radius)) |
| `‖f‖ = 1` | SOURCE | L396 |
| `∀ w, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖` | SOURCE | (eq:radius) L397-L399; closed ball L245; Euclidean norm R1 |
| `∀ V : Submodule ℂ (L2 d)` | SOURCE | L1135 |
| `FiniteDimensional ℂ V` | RULED | R9 / D-9 |
| `Module.finrank ℂ V ≤ m` | SOURCE (+R9) | L1135 "dimension at most m" |
| `∀ ε, 0 < ε → ε ≤ ε₀` | SOURCE | L1136 |

Counts: SOURCE 13, STANDING 0, TYPING 1, RULED 2 (+1 for the quantifier order), **EXCESS 0**.

Conclusion checks:
- count `s.card ≤ m^2` = "at most m² balls";
- centers unrestricted, as in the source;
- radius `(ε/ε₀)^(1/m²)` = (ε/ε₀)^{1/m²};
- closed balls (L245);
- `volume … ≤ ENNReal.ofReal (C * ε^(2d/m²))` with C > 0 = |E_ε| ≤ Cε^{2d/m²} (Lebesgue, P4);
- the conjunction "covered … In particular …" is kept as `∧`.

`effExceptionalSet` = `{z | infDist (tfShift z f) (V : Set (L2 d)) ≤ ε}` matches L133 and L818.
`stft f f w = ⟪π(w)f, f⟫_Mathlib = ⟨f, π(w)f⟩_paper = V_ff(w)` (I-1).

**Watch items.**
- The statement was compared with the source and the approved rulings directly; the earlier
  approvals were not relied on.
- The frozen statement is the approved draft, byte for byte. Its prefix hash is unchanged since
  the freeze.

### 8. Mathematics of the proof (`Provider/Thm410.lean`, `Infra/GramBeta.lean:57-85`, `Infra/Packing.lean`)
- **`gramBeta_one_mul_pow_le`** (N ≥ 1, r > 0, 0 < δ ≤ 1).
  - β(δ) = K·(1 + a/δ)^{−k}, with K = κ²/N·(2r/(√(2d)(N+1)²))^{2d}, a = dN/(2r) and
    k = 2(N−1).
  - From δ(1 + a/δ) = δ + a ≤ 1 + a: (1 + a/δ)^k δ^k ≤ (1 + a)^k, hence
    K(1+a)^{−k} δ^k ≤ K(1 + a/δ)^{−k}.
  - The rewrite of the zpow exponent `-(2*((N:ℤ)-1))` to the natural number `2*(N-1)` uses
    `Nat.cast_sub hN`.
  - This is the source's L1143-L1145 (and l.411) with N = m² + 1, so 2(N−1) = 2m².
- **ε₀, δ.**
  - N = m² + 1 and b = β(1) > 0 (`gramBeta_pos`).
  - ε₀ = √(b/(4N)) > 0, a function of (d,m,r,κ) only, chosen before f and V.
  - C = m²·|B(0,1)|/ε₀^{2d/m²} > 0.
  - δ = (ε/ε₀)^{1/m²} ∈ (0,1] (`Real.rpow_le_one`).
  - δ^{2m²} = (ε/ε₀)², so β(δ) ≥ bε²/ε₀² = 4Nε². This matches the source L1146-L1148 exactly.
- **Separation (`card_le_of_gramBeta`).** Suppose a δ-separated finset t ⊆ E_ε has more than m²
  points.
  - Take an injective N-tuple (`exists_injective_fin_of_le_card`); it is δ-separated.
  - The frozen `HRT.sum_infDist_sq_ge_gramBeta` (with N ≥ 2 and m² < N) gives
    (N − m²)/2·β(δ) = β(δ)/2 ≤ Σ dist².
  - Membership in E_ε gives Σ dist² ≤ Nε².
  - With β(δ) ≥ 4Nε² and ε > 0, this is a contradiction (`nlinarith`).
  - Term-level consumption: `HRT.Provider.card_le_of_gramBeta` uses the frozen
    `HRT.sum_infDist_sq_ge_gramBeta`, not its provider (`scratch/consume.lean`).
- **Covering.** `exists_finset_cover_of_separated_card_le` takes a separated finset of maximum
  size ≤ k (`Nat.findGreatest`).
  - If some y ∈ S were not covered, dist(y,x) > δ for every x ∈ t, so `insert y t` would be
    separated and larger. This is a contradiction.
  - Closed δ-balls therefore cover E_ε. This is source L1161.
- **Volume.** |E_ε| ≤ |⋃ closedBall| ≤ Σ volume(closedBall x δ) = #s·δ^{2d}·|B(0,1)|
  (`Measure.addHaar_closedBall`, `finrank_phase` = 2d).
  - This is at most m²·|B(0,1)|·(ε/ε₀)^{2d/m²} = Cε^{2d/m²}, using
    δ^{2d} = ε^{2d/m²}/ε₀^{2d/m²} (`Real.div_rpow`).
  - This is source L1161-L1164.
- **Smuggling and vacuity.**
  - The helper has no extra premise beyond those discharged at its single call site; its `hβ`
    is produced in the main proof.
  - Every hypothesis of the main theorem is used.
  - There are no unused-variable warnings.

### 9. Part 2: forbidden constructs (Python scan of all 65 `.lean` files, comments and strings included)
- Patterns scanned: `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`,
  `unsafe`, `csimp`, `partial`, `debug.`, `skipKernelTC`, `run_cmd`/`run_elab`/`run_meta`/
  `run_tac`, `by_elab`, `addDecl`, `elab`, `elab_rules`, `macro`, `macro_rules`, `syntax`,
  `notation`, `set_option`, `initialize`, `Lean.`, `ofReduceBool`, `trustCompiler`, `opaque`,
  `decide`, `attribute [`, `private` and `sorryAx`.
- Result: **0 hits**.
- Attributes used: `@[expose]` (30) and `@[simp]` (2).
- The only `instance` is the local `Fact` of finding 15.
- The independent walk also found no axiom, unsafe or partial constant declared in any
  `HRTLean` module.

### 10. Part 2: README, graph and manifest
- Manifest: 36 anchors, all SEALED (18 definitions and 18 theorems).
- The 16 graph nodes with `FROZEN_ANCHOR_ID` all have `LEAN_STATUS: PROVED`. For each, the
  graph's FROZEN_DECL, FROZEN_FILE and FROZEN_ABI_SHA256 equal the manifest's export, path and
  abi_sha256, and the manifest state is SEALED.
- The two theorem anchors without a node are covered in finding 13.
- Every `README.md` table row (l.16-21, l.33-42) says PROVED (sealed). Only Thm 4.10 says "audit
  pending" (finding 6).
- All 63 `HRT.*` names in the graph's `LEAN_REF` fields exist in the environment
  (`scratch/refs.lean`).
- Frozen type vs provider type `==` for 17 of 18 theorem anchors. For
  `effExceptionalSet_subset_iUnion_closedEBall` the two types differ only in the auxiliary proof
  constant `_proof_2` (frozen vs provider namespace) and are `isDefEq`. This matches the note in
  `docs/approvals/2026-12-19-phase2.md`.
- Graph LEAN_STATUS counts:
  - 16 PROVED;
  - 12 PROVED_HELPER;
  - 14 PROVED_HELPER_BY_ROUTE;
  - 6 REPLACED_BY_ROUTE (`prop:indep#expsum` PR-1, `thm:count#translate` PR-3, `lem:chi.3`
    PR-10, `eq:fwp` PR-14, `lem:blocks` and `ext:eig-continuity` PR-11/PR-12);
  - 3 NOT_STARTED;
  - 1 PARTIAL (finding 11).
- Ledger ↔ README/graph:
  - PR-1 to PR-11 are RULED (`docs/approvals/2026-12-19-routes.md`).
  - PR-12, PR-13 and PR-14 are "ruling pending", reflected at `README.md:47`.
  - S-2 records Lemma 4.5, (eq:fwp) and the smoothness of φ as not formalized, matching the
    graph's REPLACED_BY_ROUTE nodes.
- Audits on record, one row per anchor:
  - definitions: `phase1-statement-audit` (13 rows) and `phase2-statement-audit` (5
    DEFINITION_VERDICT lines);
  - Prop 3.1 → `prop31`;
  - Thm 3.5 → `thm35`;
  - Cor 3.6 and `tfShift_apply_ae` → `cor36-phase1`;
  - Cor 3.8 and Prop 3.9 → `cor38-prop39`;
  - Lemma 2.2 → `lemma22`;
  - Prop 4.1 and Thm 4.7 → `prop41-thm47`;
  - Prop 4.6 → `prop46`;
  - Prop 4.8 → `prop48`;
  - Thm 3.3 and Cor 4.9 (two parts) → `thm33-cor49`;
  - Thm 4.10 → this report;
  - `gramEig_spec`, `gramEig_unique` and `decayRadius_lt_top` → this report (finding 8).

### 11. Hygiene
- `/home/user/HRTLean`: `git status` was clean before and after the audit.
- All nine `.lake/packages` checkouts are clean.
- Both audit worktrees were removed at the end.

## Summary table

| `name` | module | source lines | MATCH or DIFF | axioms | result |
|---|---|---|---|---|---|
| `HRT.effExceptionalSet_cover_volume` | HRTLean.Frozen.Thm410 | 1134–1139 (cor:measure), 179–184 (Theorem B, κ = 1/2) | MATCH (R2, R9, R11, R12) | standard | PASS: PROVED |
| `HRT.Provider.effExceptionalSet_cover_volume` | HRTLean.Provider.Thm410 | 1141–1164 | type == frozen | standard | PASS |
| `HRT.Provider.card_le_of_gramBeta` | HRTLean.Provider.Thm410 | 1150–1159 | helper | standard | PASS as helper |
| `HRT.gramBeta_one_mul_pow_le` | HRTLean.Infra.GramBeta | 1142–1145, 411 | helper | standard | PASS as helper |
| `HRT.gramEig_spec` | HRTLean.Frozen.GramEigSpec | 321–323 | MATCH (R7) | standard | PASS: PROVED (seal checked here) |
| `HRT.gramEig_unique` | HRTLean.Frozen.GramEigUnique | 321–323 | MATCH (R7) | standard | PASS: PROVED (seal checked here) |
| `HRT.decayRadius_lt_top` | HRTLean.Frozen.DecayRadiusLtTop | 825–829 | MATCH (R8) | standard | PASS: PROVED (seal checked here) |

VERDICT PART 1: PASS
VERDICT PART 2: PASS
VERDICT: PASS

## Resolutions (orchestrator, after the audit)

- Finding 2: the graph credit for `cor:measure` stands now that this audit passed.
- Finding 3: the `Infra/GramBeta.lean` module docstring now names Theorem 4.10 as a user.
- Finding 6: `README.md` now says Phase 2 is complete, the Theorem 4.10 row reads "independent
  seal audit PASS", and a closure paragraph points to this report.
- Findings 7 and 8: this report is recorded as the independent seal audit of `gramEig_spec_v1`,
  `gramEig_unique_v1` and `decayRadius_lt_top_v1`; their README rows now read "PROVED (sealed,
  independent seal audit PASS)".
- Finding 9: the author approved PR-12, PR-13 and PR-14 on 2026-12-19 at 17:41
  America/New_York (`docs/approvals/2026-12-19-routes.md`, second approval). Their ledger Status
  cells read "RULED 2026-12-19", S-2 and `README.md` are updated.
- Findings 1, 5 and 11 to 16: no change needed.
- Still open: finding 4 (`Frozen/Defs/Character.lean` missing from the Phase 2
  `definition_closure` lists, for the next manifest version bump) and finding 10 (graph
  topology not independently reviewed).
