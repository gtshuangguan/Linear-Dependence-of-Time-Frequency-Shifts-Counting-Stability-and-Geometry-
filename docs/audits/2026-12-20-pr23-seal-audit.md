# Seal audit: route PR-23 (Theorem 5.1 and the Proposition 5.2 rate, unconditional)

- Date: 2026-12-20.
- Auditor: independent subagent with a refute-first brief. It did not write any of the audited
  code, statements, rulings, routes or records.
- Scope: commits 80c2f49..4e199b1 on `main` of `/home/user/HRTLean`
  (80c2f49 route proposal, f04f2ea port and seal, 4e199b1 approval record). Freeze base 6657a91.
  - Anchor `hausdorffEDist_effExceptionalSet_le_v1`: `HRT.hausdorffEDist_effExceptionalSet_le`,
    `HRTLean/Frozen/Thm51.lean`, provider `HRTLean/Provider/Thm51.lean` (Theorem 5.1).
  - Anchor `hausdorffEDist_effExceptionalSet_gaussWin_le_v1`:
    `HRT.hausdorffEDist_effExceptionalSet_gaussWin_le`, `HRTLean/Frozen/Prop52Rate.lean`,
    provider `HRTLean/Provider/Prop52Rate.lean` (Proposition 5.2, rate).
  - Support: `HRTLean/Infra/LojasiewiczProof.lean` (`HRT.Loj.lojasiewiczGradientInequality`),
    41 vendored files `vendor/PaperLib/**` (google-deepmind/formal-papers `6fbdced1`), Lake
    dependency TauCeti tag v4.37.0 (rev `8da081f3…`), `lakefile.toml`, `lake-manifest.json`.
  - Records: `docs/DEVIATIONS.md` (PR-23, D-22, S-4), fifth section of
    `docs/approvals/2026-12-19-routes.md`, `README.md`, `graph/DEPGRAPH.md`.
- Toolchain: Lean 4.37.1, Mathlib v4.37.1 (`58f6e1ab`), the existing `.lake` build.
- Hygiene: `/home/user/HRTLean` was only read. `git status --short` was empty at the start and at
  the end; all ten package checkouts under `.lake/packages` are clean. No `lake build`,
  `lake update`, commit, push or checkout there. Network use: one partial clone of
  google-deepmind/formal-papers and one `git ls-remote` of TauCeti. Upstream code was only read and
  diffed, never built or run. At most one heavy Lean process ran at a time.
- Scratch (all under `/tmp/audit-pr23/`):
  - tools: `tools/{closure.py,hashes.py,replay.sh}`;
    Lean: `scratch/{Walk,Axioms,ScanCtrl,SrcHash,OutHash}.lean`
  - outputs: `walk.out`, `abi.txt`, `axioms.out`, `scanctrl.out`, `leanchecker.log`,
    `replay/*.log`, `srchash.txt`, `outhash.txt`, `vendor.diff`, `closure_up.txt`,
    `lsremote.txt`, `supply_{tc,pl,hr}.txt`, `tc_mods.txt`
  - upstream clone `upstream/` (partial, blob:none), upstream file copies `up/`,
    guard-mutation copy `gcopy/` (a copy without `.git` and `.lake`).

## Verdicts

| # | Check | Result | Evidence (short; details below) |
|---|---|---|---|
| 1 | Frozen diff, manifest, graph pin | PASS | E1 |
| 2 | Providers: statements, consumed constants | PASS | E2 |
| 3 | `LojasiewiczProof` proves exactly the frozen proposition | PASS | E3 |
| 4 | Vendored code = upstream + 6 listed fixes; closure; LICENSE | PASS | E4 |
| 5 | Forbidden constructs (vendor, 5 modules; TauCeti grep) | PASS | E5 |
| 6 | Axioms: `#print axioms` and independent closure walk | PASS | E6 |
| 7 | TauCeti pin, checkout, Mathlib pin | PASS | E7 |
| 8 | Elaboration safety: ABI 60/60 | PASS | E8 |
| 9 | Guards (4 scripts), coverage of `vendor/` | PASS (gap: F1) | E9 |
| 10 | Kernel replay (leanchecker), Winding claim | PASS | E10 |
| 11 | Records (ledger, approval, README, graph) | PASS (INFO: F3, F4) | E11 |

No BLOCKER, HIGH or MEDIUM finding. One LOW finding (F1, guard coverage of third-party code) and
INFO findings F2 to F8. None needs a change to a frozen file, the manifest, or a re-seal.

VERDICT: PASS

## Findings

- **F1. LOW (tooling coverage of third-party code).** The scripted guards check the project's own
  text but do not cover the new third-party trust base well.
  - `check_frozen_anchors.py` scans every `*.lean` outside `.git` and `.lake`, so it covers
    `vendor/` for `sorry` and `axiom` (mutation-tested: both give GUARD FAILED). It does not
    flag `native_decide` or `set_option debug.skipKernelTC true` added to a vendored file
    (mutation-tested: GUARD OK), the same gap as F8 of the Phase 4 audit.
  - TauCeti lives in `.lake/packages/TauCeti` and no text guard reads it.
  - `check_duplicate_names.py --library HRTLean` covers the 116 HRTLean files only (Lean itself
    rejects duplicate declarations at import, so the build covers this).
  - So, for 31k vendored lines and 672 TauCeti modules, the effective checks are the axiom check
    and leanchecker, and neither is part of the scripted guards. Both pass today (E6, E10).
  - *Fix:* add to the seal checklist a scripted, fail-closed axiom check of every sealed export
    (e.g. `#print axioms` or a closure walk as in `scratch/Walk.lean`, failing on anything but
    `propext`, `Classical.choice`, `Quot.sound`) and a scripted leanchecker replay of the modules
    that supply constants; extend the forbidden-token scan to `native_decide`, `debug.`,
    `implemented_by`, `@[extern]` in `vendor/`.
- **F2. INFO (replay scope).** Not every module in the trust base was replayed.
  - `TauCeti.Analysis.Contour.Cycle.Winding` was not replayed. My attempt passed 11 GB RSS after
    252 s and was stopped by my watchdog, consistent with the author's out-of-memory report. The
    independent walk shows Winding declares 21 constants and none is in the union closure of the
    two theorems (E10), so the claim "supplies no constant" holds.
  - This audit replayed the 140 TauCeti modules that supply constants, not the other 531 (they
    supply nothing to the two theorems). It did not re-verify the author's "671 of 672".
  - Mathlib (2399 modules supply constants) and core were not replayed, as in earlier audits.
  - *Fix:* none needed for the seal.
- **F3. INFO (stale wording, disclosed).** The frozen docstring of
  `LojasiewiczGradientInequality` (`HRTLean/Frozen/Defs/Lojasiewicz.lean:25`) still says "it is
  not proved in this library"; the D-22 cell also keeps "not proved here" before its update note.
  The PR-23 row and the approval record say this text is historical, and the frozen file must not
  change. README says "The trust base now includes the TauCeti library"; precisely, it includes the
  672 TauCeti modules in the import closure (of about 71.8k TauCeti source files), 140 of which
  supply constants. *Fix:* optional README wording; no frozen change.
- **F4. INFO (graph vocabulary).** `ext:lojasiewicz` uses `LEAN_STATUS: PROVED_EXTERNAL`
  (`graph/DEPGRAPH.md:2099`), a value used by no other node. The other external nodes proved in
  Lean use `PROVED_HELPER` or `PROVED_HELPER_BY_ROUTE` (e.g. `ext:kyfan`, `ext:hrt96`). It can be
  read as "proved outside Lean", and the node has `ROUTES: -` although route PR-23 proves it. The
  linter accepts any value. *Fix:* use `PROVED_HELPER_BY_ROUTE` (or define `PROVED_EXTERNAL` in
  the graph conventions) and name PR-23 in the node.
- **F5. INFO (provenance of TauCeti build outputs).** The TauCeti `.olean`s in
  `.lake/packages/TauCeti` were built in a scratch checkout `/tmp/ext/tc` (their `.trace` logs
  cite `/tmp/ext/tc/...`) and copied in. `/tmp/ext/tc` is at the same rev `8da081f3…` with a clean
  tree, `diff -rq` of the two `TauCeti/` source trees is empty, a sampled `.olean` is
  byte-identical, and they were compiled by Lean 4.37.1 against this project's Mathlib. Not a
  soundness issue (the 140 supplying modules replay, E10). *Fix:* none; a later clean build in
  place removes the scratch paths.
- **F6. INFO (style).** `lakefile.toml` lines 15 and 25 are 103 and 106 characters (comments).
  All five new or changed HRTLean modules and `vendor/PaperLib/NOTICE.md` are within 100.
- **F7. INFO (build warnings).** The build traces of 9 vendored files carry 21 deprecation or
  unused-simp-argument warnings (upstream builds 4.36.0 with `warningAsError`). The other 11
  warnings are in pre-existing HRTLean files. No build log of any HRTLean or PaperLib module
  contains a `sorry` warning.
- **F8. INFO (process timing, compliant).** The seal commit f04f2ea (06:58 UTC) predates the
  approval (10:05 America/New_York = 15:05 UTC), but it was made on branch `lojasiewicz-port`
  (reflog: checkout at 06:42:25) and `main` was fast-forwarded to 4e199b1 at 15:06:54 UTC, after
  the approval. The card title in the approval section matches the decision recorded in the
  coordinator context given to this auditor; the time itself could not be checked independently.

## Evidence

### E1. Frozen diff, hashes, manifest, graph pin

- `git diff 6657a91 4e199b1 -- HRTLean/Frozen/Thm51.lean HRTLean/Frozen/Prop52Rate.lean`: one
  line each, inside the proof markers, `by sorry` →
  - Thm51: `by exact HRT.Provider.hausdorffEDist_effExceptionalSet_le hd hm hr hκ0 hκ1`
    (79 bytes, 1 line); explicit binders in order, implicit `{d} {m} {r κ}` omitted.
  - Prop52Rate: `by exact HRT.Provider.hausdorffEDist_effExceptionalSet_gaussWin_le hd hm`
    (75 bytes, 1 line).
- Independent hash recomputation from git blobs (`tools/hashes.py`): 60 ok, 0 bad at 6657a91,
  80c2f49, f04f2ea and 4e199b1 (prefix, suffix, full file, definition closures). States: 50/10,
  58/2, 60/0, 60/0 SEALED/DRAFT_SORRY.
- `git diff 80c2f49 4e199b1 -- manifest/frozen-anchors.json`: exactly two lines
  `"state": "DRAFT_SORRY"` → `"SEALED"` (the two anchors). Since 6657a91: only ten such state
  lines; no hash, ABI or source field changed.
- `sha256sum manifest/frozen-anchors.json` = `48bdbefe…d52735f` = `graph/DEPGRAPH.md:10` pin.
- Unchanged since 6657a91: `HRTLean/Frozen/Defs/*`, `scripts/`, `source/`, `lean-toolchain`.

### E2. Providers

- Text from `theorem` to `:=`: byte-identical between frozen file and provider for both anchors
  (478 and 381 bytes). Same `public import`s, same `open` lines, same `variable {d : ℕ}`;
  namespace `HRT` vs `HRT.Provider` as for every provider.
- Elaborated types (walk, `Expr` `==`): frozen type == provider type, true for both.
- Values (walk, read from the private `.olean` data):
  - frozen Thm51 = `fun … => HRT.Provider.hausdorffEDist_effExceptionalSet_le d hd m hm r κ hr hκ0
    hκ1`; provider = `HRT.hausdorffEDist_effExceptionalSet_le_of_lojasiewicz d
    HRT.Loj.lojasiewiczGradientInequality hd m hm r κ hr hκ0 hκ1`.
  - frozen Prop52Rate = `HRT.Provider.hausdorffEDist_effExceptionalSet_gaussWin_le d hd m hm`;
    provider = `HRT.hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz d
    HRT.Loj.lojasiewiczGradientInequality hd m hm`.
  - The providers consume the sealed frozen exports (modules `HRTLean.Frozen.Thm51Loj`,
    `HRTLean.Frozen.Prop52RateLoj`), written `_root_.HRT.…` in the source, not provider exports.
- Both `_of_lojasiewicz` anchors bind `{d : ℕ}` then `hL : HRT.LojasiewiczGradientInequality`.
  Dropping `hL` by instantiating it with `HRT.Loj.lojasiewiczGradientInequality` gives exactly
  the frozen type (`==` true for both). So the sealed statements are the audited `#loj`
  statements without the hypothesis.

### E3. The Łojasiewicz proof

- Frozen definition (`#print`, unchanged since 6657a91): for all `n`,
  `φ : EuclideanSpace ℝ (Fin n) → ℝ` with `AnalyticOnNhd ℝ φ Set.univ`, all `x₀` with
  `φ x₀ = 0`: `∃ c > 0, ∃ θ, 0 < θ ∧ θ < 1 ∧ ∀ᶠ x in 𝓝 x₀, c * |φ x| ^ θ ≤ ‖fderiv ℝ φ x‖`.
- PaperLib (`#check`, `LojasiewiczGradient.lean:610`): for finite-dimensional real `E`,
  `AnalyticAt ℝ U x₀ → ∃ θ ∈ Set.Ico (1/2) 1, ∃ C > 0, ∃ δ > 0, ∀ x ∈ Metric.ball x₀ δ,
  |U x - U x₀| ^ θ ≤ C * ‖fderiv ℝ U x‖`.
- Matching, point by point: analyticity at the point is weaker than on all of ℝⁿ and is
  obtained as `hφ x₀ trivial`; both sides use the operator norm of `fderiv ℝ φ x` for the same
  norm on `EuclideanSpace`; `|φ x - φ x₀|` becomes `|φ x|` by `rw [hx₀, sub_zero]`;
  `θ ∈ [1/2, 1) ⊂ (0, 1)`; `c = C⁻¹ > 0` and `C⁻¹ * |φ x|^θ ≤ C⁻¹ * (C * ‖Dφ x‖) = ‖Dφ x‖`;
  the ball is in `𝓝 x₀`. `^` is `Real.rpow` on both sides. No mismatch found.
- The walk confirms `type(HRT.Loj.lojasiewiczGradientInequality) ==
  mkConst HRT.LojasiewiczGradientInequality`, and its value mentions
  `Real.exists_lojasiewicz_gradient_of_analyticAt` (`scanctrl.out`).
- `HRTLean/Infra/LojasiewiczProof.lean` is the only HRTLean file importing PaperLib (grep).

### E4. Vendored code fidelity

- Upstream: `git clone --filter=blob:none` of google-deepmind/formal-papers; `6fbdced1` resolves
  to `6fbdced1be1c…` (author 2026-12-10, committer 2026-12-11; upstream toolchain 4.36.0, TauCeti
  v4.36.0, Mathlib v4.36.0). Files read with `git show 6fbdced1:<path>`.
- Import closure of `PaperLib.Analysis.AnalyticOMinimality.LojasiewiczGradient` inside PaperLib,
  computed from the upstream sources (`tools/closure.py`): 41 modules, equal to the 41 vendored
  files; the same closure from the vendored sources is the same set. External imports are only
  `Mathlib.*` and `TauCeti.*` (no cslib, no cslib-frontier).
- Diff of each vendored file against upstream (`vendor.diff`): 34 files byte-identical; 7 differ,
  and the differences are exactly the header notes plus the six NOTICE items:
  1. `PolynomialRootTerms`, `UniformWeierstrass`: `…Monic.OfCoeff` → `…Monic.OfCoeff.Basic`.
  2. `UniformWeierstrass`, `AnalyticCubeSkolem`: added
     `import TauCeti.Analysis.Analytic.SingularDirection`; the lemma is declared there
     (`AnalyticAt.exists_continuousLinearEquiv_analyticOrderAt_ne_top`, `#check` in
     `axioms.out`). Not compared with TauCeti v4.36.0 (not fetched).
  3. `PowerValuation`: added `import Mathlib.Analysis.SpecialFunctions.Log.Deriv`,
     `(…).log h` → `HasDerivAt.log (…) h`.
  4. `QuantifierElimination`: `Theory.Iff.mono` deleted; TauCeti's
     `FirstOrder.Language.Theory.Iff.mono` (declared in `TauCeti.ModelTheory.Equivalence`) states
     the same proposition (`T.Iff φ ψ → T ⊆ T' → T'.Iff φ ψ`).
  5. `DefinableClosure`: `dcl_le_acl` stated with `.toOrderHom`.
  6. `Stability/Pregeometry`: `; rfl` after one `simp`.
  - Header notes: the 3 files with an upstream copyright header gain one line; the 4 without one
    gain a 3-line provenance block. Unchanged files keep their upstream text.
- `vendor/PaperLib/LICENSE` is byte-identical to upstream `LICENSE` (sha256 `cfc7749b…3d30`,
  Apache License 2.0). Upstream has no NOTICE file; there is no `PaperLib/LICENSE` upstream.
- Line count of the 41 files: 30,823 ("about 31k" in the ledger).

### E5. Forbidden constructs

- grep over `vendor/PaperLib` and the 5 HRTLean modules (+ `HRTLean.lean`): 0 hits for `sorry`,
  `axiom`, `opaque`, `implemented_by`, `@[extern`, `unsafe`, `native_decide`, `ofReduceBool`,
  `reduceBool`, `trustCompiler`, `skipKernelTC`, `debug.`, `set_option`, `macro`/`elab`/`syntax`
  commands, `initialize`, `run_cmd`/`run_elab`/`run_meta`/`#eval`, `addDecl`, `megatheorem`.
  Hits for `admit` (1) and `partial` (8) are prose in docstrings; `Kernel` hits are names
  (`divKernelCoeff`).
- Upstream "megatheorems" (private axioms behind `@[megatheorem]`): no occurrence in the 41
  files; no PaperLib module outside the 41 is imported.
- TauCeti grep (whole source tree): `sorry`/`axiom` hits are docstring prose only; no
  `native_decide`, `implemented_by`, `@[extern]`, `skipKernelTC`, `debug.`; local `macro`s are
  tactic/term abbreviations (expansions are kernel-checked).
- Environment scan (walk): every axiom in the loaded environment (12,137 modules) is a core
  declaration in `Init.Prelude`/`Init.Core`; none is declared in TauCeti, PaperLib or HRTLean.
  No `opaque` declared there. The `partial`/`unsafe` items there are compiler-generated
  `_unsafe_rec`/`ctorIdx._impl` auxiliaries, none in any closure below.

### E6. Axioms

- `#print axioms` (`scratch/Axioms.lean`, `axioms.out`), each exactly
  `[propext, Classical.choice, Quot.sound]`: `HRT.hausdorffEDist_effExceptionalSet_le`,
  `HRT.hausdorffEDist_effExceptionalSet_gaussWin_le`, `HRT.Loj.lojasiewiczGradientInequality`,
  `Real.exists_lojasiewicz_gradient_of_analyticAt`, both provider exports, both
  `_of_lojasiewicz` anchors, `HRT.LojasiewiczGradientInequality`. Control: a scratch theorem
  `:= sorry` gives `[sorryAx]`.
- Independent walk (`scratch/Walk.lean`, `lake env lean --run`, `importModules` of `HRTLean` at
  the private level, `loadExts := false`; 300 s, peak RSS about 9.0 GB; `walk.out`). Walks types,
  theorem/definition values, constructors, recursor rules. Closure size / axioms reached:

| Constant | Closure | Axioms | `sorry`/`ofReduce*` names | Missing |
|---|---|---|---|---|
| `HRT.hausdorffEDist_effExceptionalSet_le` | 81572 | std | none | none |
| `HRT.hausdorffEDist_effExceptionalSet_gaussWin_le` | 81834 | std | none | none |
| `HRT.Provider.…_le` / `…_gaussWin_le` | 81571 / 81833 | std | none | none |
| `HRT.Loj.lojasiewiczGradientInequality` | 73403 | std | none | none |
| `Real.exists_lojasiewicz_gradient_of_analyticAt` | 73389 | std | none | none |
| `…_le_of_lojasiewicz` / `…_gaussWin_le_of_lojasiewicz` | 60852 / 65655 | std | none | none |

  - Only flags: the core opaques `String.Internal.append` and `Lean.opaqueId` (as in the Phase 4
    audit, F9 there). No unsafe or partial constant in any closure.
  - Controls: `sorryAx` → `[sorryAx]`; `Nat.add` → `[]`; a nonexistent name → reported missing.
- Direct-reference scan (`Axioms.lean`): 26,545 constants declared in TauCeti, PaperLib or
  HRTLean modules of this environment; none mentions `sorryAx`, `Lean.ofReduceBool`,
  `Lean.ofReduceNat` or `Lean.trustCompiler` in its type or value, and none is an axiom. Control:
  theorem values are visible in that environment (`scanctrl.out`).

### E7. TauCeti pin

- `git ls-remote https://github.com/TauCetiProject/TauCeti 'refs/tags/v4.37.0*'`:
  `refs/tags/v4.37.0` = `689eb365…` (annotated), `refs/tags/v4.37.0^{}` = `8da081f3…`.
- `lake-manifest.json` TauCeti `rev` = `8da081f38942c3b2b4930ac863f772106d6ef9d8`, inputRev
  `v4.37.0`. `.lake/packages/TauCeti`: HEAD `8da081f3…`, `git describe` = `v4.37.0`,
  `git status --short` empty (only the ignored `.lake/`).
- TauCeti's own pins vs ours: mathlib `b19a33db` (theirs, inputRev `master`) vs `58f6e1ab`
  (ours, v4.37.1). `git diff --stat b19a33db 58f6e1ab` in our Mathlib checkout: only
  `lean-toolchain` (v4.37.0 → v4.37.1). All other shared packages (batteries, aesop, Qq,
  plausible, proofwidgets, importGraph, LeanSearchClient, Cli) have identical revs. TauCeti's
  toolchain is v4.37.0; its `.olean`s here were compiled by Lean 4.37.1 against our Mathlib
  (trace logs). The difference does not matter.

### E8. Elaboration safety

- `python3 scripts/compute_abi.py manifest/frozen-anchors.json` (327 s, rc=0, `abi.txt`):
  60 of 60 hashes equal the manifest `abi_sha256`, which has not changed since 6657a91.
  Thm51 `b38e7e1d…afc45`, Prop52Rate `6615e441…7eb24`, `LojasiewiczGradientInequality`
  `57d96886…0c353`. So the private import of TauCeti/PaperLib through the providers did not
  change any elaborated frozen statement.
- Build freshness: for all 158 Lean sources (117 HRTLean incl. the root, 41 vendored), Lake's
  `Hash.ofText` of the current file equals the source hash recorded in its build `.trace`
  (`scratch/SrcHash.lean`, 158/158); every `.olean` and `.olean.private` of HRTLean and PaperLib
  matches its recorded `.hash` (`scratch/OutHash.lean`, 314/314). The checked artefacts are the
  build of the HEAD sources. HRTLean and PaperLib were built with LEAN_PATH inside the project.

### E9. Guards (HEAD 4e199b1)

| Command | Output | rc |
|---|---|---|
| `check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json` | `GUARD OK` | 0 |
| `check_lean_modules.py --root .` | `PASS (158 Lean files, …)` (vendor included) | 0 |
| `check_duplicate_names.py --root . --library HRTLean` | `PASSED (116 files)` | 0 |
| `proof_depgraph.py --db … --source-root . --require-all-reachable --check` | - | 0 |

(The graph check prints nothing.)

Coverage mutations, in the copy `gcopy/` (each reverted; the file is byte-identical afterwards):

| Mutation in `vendor/PaperLib/ModelTheory/Saturation/Defs.lean` | Frozen-anchor guard |
|---|---|
| `theorem audit_junk : False := sorry` | FAILED ("unauthorized `sorry`") |
| `axiom audit_ax : False` | FAILED ("project-owned `axiom`") |
| `theorem … := by native_decide` | OK (F1) |
| `set_option debug.skipKernelTC true in theorem …` | OK (F1) |

The guard's `draft_allowlist` applies only to DRAFT_SORRY anchors; both anchors now have empty
allowlists.

### E10. Kernel replay

- `lake env leanchecker <Module>` (never `--fresh`), one at a time (`tools/replay.sh`,
  `leanchecker.log`, `replay/*.log`): 232 of 232 rc=0, all logs empty, 1002 s in total
  (3 to 6 s each).
  - The 5 new modules: `HRTLean.Infra.LojasiewiczProof`, `HRTLean.Provider.Thm51`,
    `HRTLean.Provider.Prop52Rate`, `HRTLean.Frozen.Thm51`, `HRTLean.Frozen.Prop52Rate`.
  - All 41 PaperLib modules.
  - The 46 other HRTLean modules that supply constants to the two theorems (this includes
    `Provider.Thm51Loj`, changed after the Phase 4 audit's full replay).
  - The 140 TauCeti modules that supply constants to the two theorems.
- leanchecker loads the exported, server and private parts and replays the most private part
  (toolchain source `src/lean/LeanChecker.lean`), so theorem bodies are rechecked. Controls:
  `-v` prints "replaying HRTLean.Infra.LojasiewiczProof"; a nonexistent module gives rc=1.
- Module mapping of the union closure of the two sealed theorems (85,698 constants): 2,779
  modules supply constants: 140 TauCeti (of 672 in the import closure), 23 PaperLib (of 41),
  51 HRTLean, 2,399 Mathlib. `TauCeti.Analysis.Contour.Cycle.Winding` is in the import closure,
  declares 21 constants, and supplies 0 (claim verified). Its replay exceeded 11 GB RSS at 252 s
  and was stopped by the audit's watchdog (`replay/Winding.log`; F2).

### E11. Records

- PR-23 row: source commit, licence, 41-file closure, 6 fixes, TauCeti tag, θ range, `c = 1/C`,
  "672, of which 140 supply constants", "41 PaperLib files" replayed and the Winding note all
  agree with E3, E4, E7, E10. "Same statements" agrees with E1, E2, E8. Status
  "RULED 2026-12-20". The post-approval change to the Cost cell is disclosed in the approval.
- D-22 update note and S-4 addition: accurate (Theorem D (1) is now unconditional: both anchors
  sealed with standard axioms only).
- Approval section: route row only, not standing; consistent with E1 to E10; timing in F8.
- README: the Łojasiewicz row ("PROVED as `HRT.Loj.lojasiewiczGradientInequality` …"), the
  Thm 5.1 and Prop 5.2 rate rows ("PROVED (sealed, route PR-23; independent seal audit
  pending)"), "the project has no `sorry`" (grep of `HRTLean/`, `vendor/`; no `sorry` warning in
  any build trace), "only `HRTLean/Infra/LojasiewiczProof.lean` imports it", and the axiom claim
  (E6) are accurate. Wording note in F3.
- `vendor/PaperLib/NOTICE.md`: accurate (41 files, upstream commit and date, Lean 4.36.0
  upstream, Apache-2.0, AI-generation warning as in the upstream README, the six changes).
- Graph: `thm:global` and `prop:gauss-hausdorff` PROVED with `ROUTES: …#pr23`; the two new route
  nodes `thm:global#pr23`, `prop:gauss-hausdorff#pr23` (`PROVED_HELPER_BY_ROUTE`) cite the right
  Lean names and bodies; the `#loj` nodes keep `PROVED_RELATIVE`; `ext:lojasiewicz` cites
  `HRT.Loj.lojasiewiczGradientInequality` (status value: F4). No overclaim found.

## Memory

Memory was not consulted. Nothing in this report comes from memory.

VERDICT: PASS

## Resolution (2026-12-20, orchestrator)

- F1 (LOW): new scripted check `scripts/check_trust_base.py` with `scripts/TrustBase.lean`,
  listed in the README checks and part of the seal routine from now on.
  - Token scan of `HRTLean/` and `vendor/` (comments removed) for `native_decide`,
    `set_option debug.`, `implemented_by`, `@[extern]`, `unsafe`, `ofReduceBool`, `ofReduceNat`,
    `trustCompiler`.
  - Fail-closed closure walk (no `#print axioms`) of every manifest export plus
    `HRT.Loj.lojasiewiczGradientInequality`: fails on an axiom other than `propext`,
    `Classical.choice`, `Quot.sound`, on unsafe or partial constants, on opaque constants
    outside Lean core and Mathlib, and on sorry-like names. It writes the supplying modules
    outside core and Mathlib.
  - `--replay`: `lake env leanchecker` on each supplying module, one at a time.
  - Result at this commit: token scan OK (157 files); closure walk OK (61 roots, 88,726
    constants, axioms propext, Classical.choice, Quot.sound only); replay 279/279 modules pass.
- F2 (INFO): no change. The replay list of F1 now covers every supplying module outside core
  and Mathlib (116 HRTLean, 23 PaperLib, 140 TauCeti); Winding supplies nothing and is not on it.
- F3 (INFO): D-22 now reads "not proved here until route PR-23"; README states the trust base
  precisely (672 TauCeti modules in the import closure, 140 supplying constants). The frozen
  docstring is unchanged, as the frozen files must not change.
- F4 (INFO): `ext:lojasiewicz` now uses `LEAN_STATUS: PROVED_HELPER_BY_ROUTE`; its NOTE names
  PR-23 and explains that the graph tool forbids ROUTES on external nodes, so the route nodes
  are `thm:global#pr23` and `prop:gauss-hausdorff#pr23`.
- F5 (INFO): no change; a later clean build in place removes the scratch paths from traces.
- F6 (INFO): the two long comment lines in `lakefile.toml` are wrapped.
- F7, F8 (INFO): no change.
