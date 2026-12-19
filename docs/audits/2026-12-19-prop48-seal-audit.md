# Seal audit: Proposition 4.8

- Manifest id: `countingFn_eq_least_cover_v1` (`HRT.countingFn_eq_least_cover`).
  Seal commit: ed60d88 (parent b40c288).
- Auditor: independent reviewer agent with a refute-first brief. It worked in a separate worktree
  (`/tmp/audit48/wt` at ed60d88) that shared only `.lake/packages`, and changed no file in
  `/home/user/HRTLean`. All scratch Lean files (`walk.lean`, `probe48.lean`, `typeeq.lean`,
  `refs.lean`, `harness_check.lean`) are under `/tmp/audit48/`, outside the repository.
- Date: 2026-12-19.

## Verdict: **PASS**

No BLOCKER, HIGH or MEDIUM finding. Seal mechanics, build, ABI, axioms, kernel replay,
statement fidelity and the mathematics of route PR-12 all check out. The findings below are
stale documentation and process items (LOW), plus INFO notes.

## Findings

1. **LOW: documentation still describes the state before PR-12.** The seal changed the statuses of
   `lem:blocks` and `ext:eig-continuity` to REPLACED_BY_ROUTE but left three texts that contradict
   that:
   - `docs/DEVIATIONS.md:44` (PR-11, "Reason and cost" cell): "Cost: Lemma 4.5 (`lem:blocks`) is no
     longer proved through Prop 4.6 and is still owed by Prop 4.8 (or a route of its own)." After
     PR-12, Prop 4.8 no longer owes it.
   - `graph/DEPGRAPH.md:1017` (node `lem:blocks`): `NOTE: Not frozen (ruling R12); proved as an
     internal helper.` No Lean declaration exists: the node's own LEAN_NOTE (l.1016) says "no Lean
     declaration".
   - `graph/DEPGRAPH.md:986` (node `ext:eig-continuity`): `NOTE: ... Must be proved in Lean.` The
     node is now REPLACED_BY_ROUTE and no credited node needs it.

   The linter does not interpret these fields, so all guards pass.
2. **LOW (scope and process): Lemma 4.5 is now not formalized anywhere, and PR-12 has no author
   ruling.** The author-approved R12 text (`docs/approvals/2026-12-19-phase2-proposal.md:60`) says
   "Lemma 4.5 (block compactness) is proved as a step of Props 4.6 and 4.8". With PR-11 and PR-12,
   no Lean proof of Lemma 4.5 exists or is planned. S-2 (`docs/DEVIATIONS.md:52`, "Proved as steps
   where the frozen proofs need them") technically covers this, and the README (l.44–45) says Props
   4.6 and 4.8 are proved without it. Still, neither S-2 nor the README states the consequence
   outright: Lemma 4.5 will not be formalized. Under the ledger's own rule, ROUTE rows need no
   ruling. The earlier audit's process item (Prop 4.6 audit, finding 4: one author-ruling request
   covering every ROUTE row) should now include PR-12 and say explicitly that Lemma 4.5 drops out
   of scope. Nothing in the frozen statement depends on this.
3. **INFO: graph wording.** `graph/DEPGRAPH.md:1256` (`prop:counting-covering#riesz`
   SOURCE_CONCLUSION): "some S in {1..n}" should read "some nonempty S ⊆ {1..n}" to match
   `HRT.Provider.exists_spanning_riesz`. The Lean helper takes a subset `A ⊆ Fin n` and requires
   `A.Nonempty → S.Nonempty`.
4. **INFO: helper docstrings.**
   - `exists_spanning_riesz_bounded` (`HRTLean/Provider/Prop48.lean:247–248`) promises "a subset S
     as in `exists_spanning_subset`". At the actual configuration Z the subset is independent (it
     has a Riesz bound), but it is not shown to span. The conclusion carries only `S ⊆ A`,
     nonemptiness, the Riesz bound and `#A ≤ N(#S)`.
   - `exists_spanning_subset` (l.173–179) does not state spanning in its conclusion. Spanning is
     only how the proof gets `#A ≤ N(#S)`.

   Both are wording only. The mathematics is correct (see Evidence 8).
5. **INFO: `‖f‖ = 1` is used only to derive `f ≠ 0`** (`HRTLean/Provider/Prop48.lean:456`). PR-11
   discloses the same fact for Prop 4.6; PR-12 does not. Harmless: the frozen statement keeps the
   source hypothesis.
6. **INFO (pre-existing, outside the seal diff): `Frozen/Defs/Character.lean` is missing from the
   definition closure** of this anchor (and of the other Phase 2 anchors), and
   `HRTLean/Frozen/Defs/Modulation.lean` depends on an Infra theorem:
   - `modulation` is built from `(memLp_character_mul b f).toLp _`. The function is fixed by the
     statement of `HRT.memLp_character_mul` (`HRTLean/Infra/Character.lean:33–34`, `fun t =>
     character b t * f t`), which no hash covers.
   - Neither file has changed since the Phase 1 freeze bea2169 (`git log`), and the sealed tfShift
     characterization pins the behaviour.

   This is the same issue as Prop 4.6 audit finding 5, still open.
7. **INFO (pre-existing): five Lean lines are over 100 characters**, all in files this seal did not
   touch: `Infra/Gabor.lean:131` (101), `Infra/StftDecay.lean:179` (101),
   `Provider/GramEigSpec.lean:25` (101), `Provider/Lemma22.lean:10` (105),
   `Frozen/GramEigSpec.lean:28` (101, frozen). There are none in `Provider/Prop48.lean`,
   `Frozen/Prop48.lean` or `HRTLean.lean`.
8. **INFO: graph conventions are unchanged and consistent.** The credited route
   `prop:counting-covering#riesz` depends on `sec2.1#weyl`, whose status is PARTIAL. The part it
   uses (the π composition law `HRT.tfShift_tfShift`, through
   `exists_norm_sum_tfShift_sub`) is proved; the ρ relation is not used. This is the same
   convention as PR-11, which the Prop 4.6 audit accepted. README l.40 says "seal audit pending";
   update it when this audit is recorded.
9. **INFO (tooling):**
   - The constant walk runs in the elaborated environment (`run_cmd` after `import`). It computes
     the axioms from the terms themselves and uses no stored axiom data.
   - Kernel replay has no "bad olean" negative control. The only replay control shows that a
     failing `leanchecker` run gives rc=1 and that the harness records it.
   - The skill's StmtCheckDriver was not used: it does not compile on 4.37.1, so own probes replace
     it.

## Evidence checked

### 1. Seal diff, hashes, pin, statement
- `git diff --stat b40c288 ed60d88`: 7 files, namely `HRTLean.lean` (+2 root imports),
  `HRTLean/Frozen/Prop48.lean` (1 line), `HRTLean/Provider/Prop48.lean` (+568),
  `README.md`, `docs/DEVIATIONS.md` (+1 row PR-12), `graph/DEPGRAPH.md`,
  `manifest/frozen-anchors.json` (1 line). Nothing changed under `HRTLean/Frozen/Defs/`, in other
  frozen files, in `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` or `scripts/`. The diff
  stat for those paths is empty.
- Frozen body: `-  by sorry` / `+  by exact HRT.Provider.countingFn_eq_least_cover hd f hf hm`. The
  explicit binders are `(hd) (f) (hf) {m} (hm)`, so the arguments `hd f hf hm` are in order. The
  compiled value is `fun {d} hd f hf {m} hm => HRT.Provider.countingFn_eq_least_cover hd f hf hm`.
- Manifest diff: only `"state": "DRAFT_SORRY"` → `"state": "SEALED"`. `implementation` is
  `{module: HRTLean.Provider.Prop48, export: HRT.Provider.countingFn_eq_least_cover}`;
  `draft_allowlist` is empty.
- Hashes were recomputed independently from git blobs (`/tmp/audit48/tools/hashes.py`, using the
  same prefix/suffix split as the guard) for all 36 anchors:
  - b40c288: 36 ok / 0 bad (31 SEALED, 5 DRAFT).
  - ed60d88: 36 ok / 0 bad (32 SEALED, 4 DRAFT).
  - Prop 4.8: prefix `a6439def…19be`, suffix `0c7ddba2…9df9`, 10 definition-closure files all
    matching (`CountingFn 4dd5c9ed…`, `EffExceptionalSet af0a8139…`, …, `Translation d04a424a…`).
  - `git log -S` shows that the prefix hash and the ABI hash `90248d76…7e84` were introduced at the
    freeze commit 14bfec3 and never changed. The frozen file was touched only at 14bfec3 and
    ed60d88.
- Manifest sha256 at ed60d88 is `0cabc954…a55a`, which equals the `FROZEN_MANIFEST` pin in
  `graph/DEPGRAPH.md:10`. The parent value was `8942d1ba…dfbf`.
- The statement text (l.29–33) is character-identical to the approved draft
  (`docs/approvals/2026-12-19-Phase2Draft.lean.txt:201–205`) and to the parent commit. The Phase 2
  statement audit row for Prop 4.8 reads PASS, with bins T 1, S 4, R 1, EXCESS 0.

### 2. Guards (in the worktree)
- `check_frozen_anchors.py`: `FROZEN-ANCHOR GUARD OK`, rc=0.
- `check_lean_modules.py`: `PASS (62 Lean files, 0 comparator configurations)`, rc=0.
- `check_duplicate_names.py`: `PASSED (62 files)`, rc=0.
- `proof_depgraph.py --check --require-all-reachable`: rc=0.
- Negative controls:
  - Frozen guard on a copy of the tree: body `… hd f hf` (missing binder) → FAILED; body
    `by simpa using …` → FAILED.
  - Graph linter on copies: a wrong EDGE for `prop:counting-covering#riesz` → rc=1 ("needs exactly
    one EDGE"); a stale manifest pin → rc=1.

### 3. Build
- `lake build` exit 0: `Build completed successfully (18571 jobs)`. All 62 project modules
  (`Built HRTLean…` ×62) were compiled from source in the worktree.
- Warnings: exactly 4, all `declaration uses 'sorry'`, in `Frozen/Cor49Card.lean:29`,
  `Frozen/Thm410.lean:28`, `Frozen/Cor49Ineq.lean:27` and `Frozen/Thm33.lean:29`. There were no
  other warnings and no warnings from `Provider/Prop48`.

### 4. ABI
- `compute_abi.py manifest/frozen-anchors.json` (3m46s): rc=0, 36 lines, **36/36** match the
  manifest by export name. Prop 4.8: `90248d767b05a860…7e84`.

### 5. Axioms (independent walk, `/tmp/audit48/walk.lean`)
The walk is iterative over the type, the value, the constructors, the recursor rules and the
inductive families of every constant. It flags non-standard axioms, `sorryAx`, `unsafe`,
`partial` (an opaque constant with an `_unsafe_rec` sibling, or a definition with partial safety),
`implemented_by` and `extern`.

| root | closure | axioms | hard flags |
|---|---|---|---|
| `HRT.countingFn_eq_least_cover` | 49048 | propext, Classical.choice, Quot.sound | none |
| `HRT.Provider.countingFn_eq_least_cover` | 49047 | propext, Classical.choice, Quot.sound | none |
| control: custom axiom | 11 | auditCustomAxiom | NONSTANDARD_AXIOM ✓ |
| control: `sorry` | 309 | sorryAx | SORRY ✓ |
| control: `partial def` | 11 | – | PARTIAL ✓ |
| control: `unsafe def` | 8 | – | UNSAFE ✓ |
| control: `native_decide` | 125 | `auditNative._native.native_decide.ax_1_1` | NONSTANDARD_AXIOM ✓ |
| control: DRAFT `HRT.effExceptionalSet_cover_volume` (Thm410) | 34483 | + sorryAx | SORRY ✓ |
| control: clean `1 + 1 = 2` | 32 | – | none ✓ |

- The target closure contains 192 HRT-owned constants. None of them is `implemented_by`,
  `extern` or opaque.
- The closure also contains 17 `implemented_by` and 58 `extern` constants, all from core Lean
  (`Nat.add`, `Array.foldlM`, `…ctorIdx`, …). These affect only compiled code, not the kernel.
- Whole project (all 62 modules imported, including the four DRAFT modules): 362 constants. The
  only bad leaf in the union closure is `sorryAx`. The flagged constants are exactly the four DRAFT
  anchors: `HRT.posSemidef_projGram_sub_gramBeta` (Thm33), `HRT.sum_infDist_sq_ge_gramBeta`
  (Cor49Ineq), `HRT.card_le_of_separated_subset_effExceptionalSet` (Cor49Card) and
  `HRT.effExceptionalSet_cover_volume` (Thm410).
- Static grep of `HRTLean/` for sorry, admit, axiom, native_decide, unsafe, implemented_by,
  extern, partial, ofReduceBool, run_cmd/elab/macro/initialize, maxHeartbeats, maxRecDepth,
  opaque and `set_option`: the only hits are the four DRAFT `by sorry` lines. There is no
  `set_option` anywhere in the project.

### 6. Kernel replay
- The project import closure of `HRTLean.Frozen.Prop48` has 37 modules: 15 Frozen/Defs, 6 Frozen
  (GramEigSpec, Lemma22, Prop31, Prop39, Prop48, Thm35), 7 Infra and 9 Provider (GramEigSpec,
  Lemma22, Prop31, Prop39, Prop46, Prop48, TfShiftApplyAe, Thm35, Thm47).
- `lake env leanchecker <Module>` (not `--fresh`) returned **rc=0 on 37/37**. Control: a
  nonexistent module gives rc=1, so the harness captures failures.
- No DRAFT module (Thm33, Cor49Ineq, Cor49Card, Thm410 or their providers) is in the closure.
  Those eight modules are also the only ones the root `HRTLean.lean` does not import.

### 7. Statement fidelity (L1047–L1049, rulings R1, R2, R6, R9)
- Binder bins:
  - TYPING: `{d : ℕ}`, and `K : ℕ` with `countingFn f m = ↑K` (ℕ∞ per D-6/R6; the equality
    asserts finiteness, which "is a positive integer" implies).
  - RULED: `hd : 1 ≤ d` (R2).
  - SOURCE: `f`, `hf : ‖f‖ = 1`, `m`, `hm : 1 ≤ m`.
  - EXCESS: 0.
- Inner structure:
  - `IsLeast {K' | 0 < K' ∧ P K'} K` means "smallest positive integer".
  - The quantifier order is ∀δ>0 ∃ε>0 ∀V. That is what "for every δ there exists ε such that for
    every V" says.
  - V is `Submodule ℂ (L2 d)` with `FiniteDimensional` and `finrank ≤ m` (R9; includes V = 0).
  - Covers are `Finset (Phase d)` with `card ≤ K'` and closed balls (`closedBall`, R9 from
    l.245–246), with the Euclidean metric on `WithLp 2` (R1).
  - E_ε is `infDist ≤ ε` (l.133, l.818).
- Probes (`/tmp/audit48/probe48.lean`) all compile, rc=0, with only the standard axioms:
  - **P1/P1′:** `countingFn` written as `⨆ Λ, ⨆ (finrank (span (π·f '' Λ)) = m), encard {z | π(z)f
    ∈ span}`, E_ε written as `infDist (tfShift z f) V ≤ ε`, the cover written as
    `∃ x ∈ s, dist z x ≤ δ`, and `IsLeast` written as membership plus a lower bound. The export
    closes this hand-unfolded statement, and the hand-unfolded statement gives back the frozen
    type.
  - **P2:** `countingFn f m ≠ ⊤`. Every witness K equals `(countingFn f m).toNat`, and `m ≤ K`.
  - **P3:** the hypotheses are satisfiable: `∃ f : L2 1, ‖f‖ = 1`, built from a normalized
    `indicatorConstLp` of the unit ball.
  - **P4:** at m = 1 the export gives K = 1, i.e. one δ-ball for every V of dimension ≤ 1.
  - **P5:** ε is a real constraint. Any ε with a finite δ-cover at V = ⊥ satisfies ε < 1, because
    E_ε(f,⊥) is the whole unbounded phase space when ε ≥ 1. So the export's ε lies in (0,1).
  - **P6:** K is unique.
- Negative controls: 10/10 mutated statements are rejected by `fail_if_success`. Each mutation
  elaborates on its own as a `def`. The mutations are: open balls; `card < K'`; `finrank ≤ m+1`;
  radius δ/2; N(m+1); IsGreatest; strict `< ε`; no `0 < K'`; ε before δ; `finrank = m`.
- Harness checks: the exact frozen type is accepted (positive control), and `fail_if_success` on
  that type errors.
- Provider type and frozen type are alpha-equal (`==` true; they differ only in binder names);
  level parameters `[]`.

### 8. Route review (PR-12)
Every step was checked against `HRTLean/Provider/Prop48.lean`:
- **`exists_riesz_of_li`:** gives a Riesz constant by minimizing over a compact unit sphere of
  coefficients.
- **`eventually_riesz`:** the bound η/4 persists nearby (Cauchy–Schwarz and `2a²+2b²`).
- **`exists_spanning_subset`:** a maximal independent subset spans the other shifts. Then
  `gaborSpan f (A.image Z) = span S`, `finrank = #S`, and `A.image Z ⊆ E(f, span)` give
  `#A ≤ N(#S)`.
- **`exists_spanning_riesz_bounded`:**
  - The configuration set (closed ball, δ-separated, padded with 0 off A) is compact, and
    δ-separation makes every configuration in it injective on A.
  - A finite subcover gives a common η (`exists_pos_forall_mem`).
  - The inequality `#A ≤ N(#S)` does not depend on Z, so carrying S over to nearby Z is valid.
- **`exists_spanning_riesz`:**
  - Strong induction, with a common η′ over all proper subsets and ε = η′/(2n).
  - Gap case: A₁ and A₂ are proper and nonempty, cross inner products are ≤ ε because
    ‖Z j − Z i‖ > ρ, and `riesz_of_split` gives η′ − nε = η′/2. Superadditivity (sealed
    `HRT.countingFn_superadditive`, with both #Sᵢ ≥ 1) gives `#A ≤ N(#S₁ + #S₂)`.
  - Bounded case: translation preserves |cᵢ| (`exists_norm_sum_tfShift_sub`). η is chosen before
    Z.
- **Main theorem:**
  - ε = √(η/(8(K+1))), so 4(K+1)ε² = η/2.
  - For K+1 δ-separated points of E_ε there are points pᵢ ∈ V with ‖π(zᵢ)f − pᵢ‖ < 2ε, so
    ηT ≤ ‖∑cᵢπ(zᵢ)f‖² ≤ (K+1)T·4ε² = ηT/2, hence T = 0. The pᵢ (i ∈ S) are independent, so
    #S ≤ dim V ≤ m, and K+1 ≤ N(#S) ≤ N(m) = K (monotonicity needs #S ≥ 1, which holds).
  - A maximal separated subset gives the cover. ε does not depend on V.
- **Minimality:** K′ < K gives a Λ with finrank m and #E > K′. Take K′+1 of those points and let D
  be their minimal distance. E ⊆ E_ε, and the pigeonhole lemma `card_lt_of_cover` (radius D/3)
  forces more than K′ balls.
- **Positivity:** m ≤ N(m) (`natCast_le_countingFn`). **Finiteness:** N(1) = 1, and for m ≥ 2
  `N(m) ≤ m²−1` (sealed `HRT.exceptionalSet_encard_le`).

The route is sound and not circular. The PR-12 ledger row (`docs/DEVIATIONS.md:45`) accurately
describes the proof.

Docstrings: all 10 provider theorems have one. They are accurate except for the wording points in
finding 4. All 9 helpers are used: `exists_riesz_of_li` and `eventually_riesz` →
`…_bounded`; `exists_spanning_subset` → `…_bounded`; `…_bounded` → `exists_spanning_riesz`;
`linearIndependent_subtype_of`, `countingFn_mono`, `countingFn_ne_top`, `exists_spanning_riesz`
and `card_lt_of_cover` → main. All graph LEAN_REF names resolve (`/tmp/audit48/refs.lean`).

Graph (own parser, `/tmp/audit48/tools/graph.py`):
- 50 nodes and 96 edges; 0 nodes whose EDGE set differs from DEPS ∪ ROUTES.
- Both new route nodes have `ROUTE_FOR: prop:counting-covering` and are listed in its ROUTES.
- `prop:counting-covering` is PROVED, with DEPS `prop:superadd` (PROVED), `sec3#N1`
  (PROVED_HELPER_BY_ROUTE), `thm:count` (PROVED) and `sec4#packing` (PROVED_HELPER). Its credited
  route `#riesz` is PROVED_HELPER_BY_ROUTE, with DEPS `lem:chi.4`, `ext:strong-continuity`
  (PROVED_HELPER), `eq:modulus` and `sec2.1#weyl` (PARTIAL; see finding 8).
- `lem:blocks` is used only by `prop:hrt-equiv#blocks` and `prop:counting-covering#blocks`, both
  NOT_STARTED and uncredited. `ext:eig-continuity` is used only by `lem:blocks`. Their
  REPLACED_BY_ROUTE statuses are therefore consistent, and EXTERNAL_POLICY holds: the remaining
  EXTERNAL node `ext:moyal` feeds only `eq:fwp`, which is not credited.
- `prop:hrt-equiv#blocks` still has DEPS `lem:blocks` and ROUTE_FOR `prop:hrt-equiv`, which is
  consistent.

### 9. Documentation
- README l.40: `| Prop 4.8 | HRT.countingFn_eq_least_cover | PROVED (sealed; seal audit pending) |`.
- README l.44–45: "Props 4.6 and 4.8 are proved without it (routes PR-11 and PR-12)". Accurate.
- DEVIATIONS PR-12 row (l.45): 5 cells; no unescaped `|` inside code spans (`\|cᵢ\|` is escaped).
  All other PR rows are also 5 cells.
- Graph `prop:counting-covering`:
  - LEAN_STATUS PROVED.
  - LEAN_REF `HRT.countingFn_eq_least_cover`.
  - LEAN_NOTE quotes the exact seal body and names `countingFn_ne_top`, `countingFn_mono` and
    `lt_iSup` minimality. Accurate.
- Stale texts: see finding 1.

### 10. Style
- Lines over 100 Unicode characters in the seal's Lean files (`Provider/Prop48.lean` with 576
  lines, `Frozen/Prop48.lean`, `HRTLean.lean`): 0. There are no tabs and no trailing whitespace.
- Pre-existing long lines elsewhere: see finding 7.
- No unused helpers. Every main declaration has a docstring.

| `name` | module | source lines | MATCH or DIFF | axioms | result |
|---|---|---|---|---|---|
| `HRT.countingFn_eq_least_cover` | HRTLean.Frozen.Prop48 | 1047–1049 | MATCH (R1, R2, R6, R9) | standard | PASS: PROVED |
| `HRT.Provider.countingFn_eq_least_cover` | HRTLean.Provider.Prop48 | 1051–1103 | MATCH type (alpha-equal); route PR-12 | standard | PASS |
| `HRT.Provider.exists_spanning_riesz` | HRTLean.Provider.Prop48 | PR-12 (replaces 1059–1087) | helper | standard | PASS as helper |
| `HRT.Provider.exists_spanning_riesz_bounded` | HRTLean.Provider.Prop48 | PR-12 | helper | standard | PASS as helper |
| `HRT.Provider.exists_spanning_subset` | HRTLean.Provider.Prop48 | PR-12; 643 | helper | standard | PASS as helper |
| `HRT.Provider.eventually_riesz` | HRTLean.Provider.Prop48 | PR-12 | helper | standard | PASS as helper |
| `HRT.Provider.exists_riesz_of_li` | HRTLean.Provider.Prop48 | PR-12 | helper | standard | PASS as helper |
| `HRT.Provider.linearIndependent_subtype_of` | HRTLean.Provider.Prop48 | – | helper | standard | PASS as helper |
| `HRT.Provider.countingFn_mono` | HRTLean.Provider.Prop48 | 1089 | helper | standard | PASS as helper |
| `HRT.Provider.countingFn_ne_top` | HRTLean.Provider.Prop48 | 649 | helper | standard | PASS as helper |
| `HRT.Provider.card_lt_of_cover` | HRTLean.Provider.Prop48 | 1100–1102 | helper | standard | PASS as helper |

"standard" means `propext`, `Classical.choice` and `Quot.sound`, as found by the independent
constant walk.

```
DRAFT_ANCHORS: 4 (Thm33, Cor49Ineq, Cor49Card, Thm410)
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_AND_AUDITED: 1 (HRT.countingFn_eq_least_cover)
```

## Resolutions (recorded by the orchestrator)

1. Fixed: the PR-11 cost cell now says Lemma 4.5 is needed by no Lean proof after PR-12; the
   `lem:blocks` and `ext:eig-continuity` NOTE fields now say they are not formalized / not needed,
   in line with REPLACED_BY_ROUTE.
2. Recorded: S-2 and the README now state that Lemma 4.5 is not formalized. On 2026-12-19 the
   author approved route rows PR-1 to PR-11 once (`docs/approvals/2026-12-19-routes.md`); PR-12's
   Status cell reads "ruling pending", and the ruling is requested separately with Lemma 4.5 named
   as dropping out of scope.
3. Fixed: the SOURCE_CONCLUSION of `prop:counting-covering#riesz` reads "some nonempty S subset of
   {1..n}".
4. Fixed: the docstrings of `exists_spanning_subset` and `exists_spanning_riesz_bounded` now say
   what their conclusions state (independence and the counting bound; S need not span at Z).
   Docstrings only; no statement or proof changed.
5. Fixed: PR-12 now discloses that `‖f‖ = 1` is used only for `f ≠ 0`.
6. Open (unchanged): `Frozen/Defs/Character.lean` to be added to the definition closures at the
   next manifest version bump (same as the Prop 4.6 audit, finding 5).
7. Open (unchanged): pre-existing long lines in files outside this seal; to be wrapped when those
   files are next touched (`Frozen/GramEigSpec.lean` is frozen and stays as approved).
8. Fixed: README row for Prop 4.8 reads "PROVED (sealed, independent seal audit PASS)".
9. Noted; no change.
