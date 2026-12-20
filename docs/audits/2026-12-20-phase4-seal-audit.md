# Seal audit: Phase 4 (Theorem D, Propositions 5.2 and 5.3, Corollary 5.4, companions)

- Manifest ids (frozen file `HRTLean/Frozen/<M>.lean`, provider `HRTLean/Provider/<M>.lean`,
  provider export `HRT.Provider.<name>`):
  1. `nondegMatrix_hermiteSpan_eq_zero_v1`: `HRT.nondegMatrix_hermiteSpan_eq_zero`,
     M = `HermiteM0`.
  2. `memH1_iff_lineDeriv_v1`: `HRT.memH1_iff_lineDeriv`, M = `MemH1IffLineDeriv`. Support:
     `Infra/SobolevFourier.lean`.
  3. `tendsto_hausdorffEDist_ellipsoid_v1`: `HRT.tendsto_hausdorffEDist_ellipsoid`, M = `Prop53`.
  4. `volume_effExceptionalSet_isEquivalent_v1`: `HRT.volume_effExceptionalSet_isEquivalent`,
     M = `Cor54`.
  5. `hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin_v1`:
     `HRT.hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin`, M = `GaborSpanGaussOrder`.
  6. `exists_le_hausdorffEDist_effExceptionalSet_gaussWin_v1`:
     `HRT.exists_le_hausdorffEDist_effExceptionalSet_gaussWin`, M = `Prop52Sharp`.
  7. `hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz_v1`:
     `HRT.hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz`, M = `Prop52RateLoj`.
  8. `hausdorffEDist_effExceptionalSet_le_of_lojasiewicz_v1`:
     `HRT.hausdorffEDist_effExceptionalSet_le_of_lojasiewicz`, M = `Thm51Loj`.
  - New support modules: `Infra/Lojasiewicz.lean`, `Infra/ExcDist.lean`,
    `Infra/TFShiftDeriv.lean`, `Infra/SobolevFourier.lean`, `Infra/ExpIntegral.lean`,
    `Infra/Ellipsoid.lean` (and the other Phase 4 `Infra` files imported by the providers).
  - Definitions in the statements: `LojasiewiczGradientInequality_v1`, `memH1_v1`,
    `ellipsoid_v1`, `hermiteSpan_v1`, and the earlier `nondegMatrix_v1`, `exceptionalSet_v1`,
    `effExceptionalSet_v1`, `gaborSpan_v1`, `gaussWin_v1`, `stft_v1`, `tfShift_v1` and their
    closures.
  - Out of scope, still DRAFT_SORRY: `HRT.hausdorffEDist_effExceptionalSet_le` (`Frozen/Thm51`)
    and `HRT.hausdorffEDist_effExceptionalSet_gaussWin_le` (`Frozen/Prop52Rate`). Checked only
    that nothing sealed depends on them.
- Source: `source/arxiv_version.tex`, sha256 `365cb4a3…dc18`. This equals the manifest revision
  and `source/SHA256SUMS`. Manifest ranges: (1) L1404; (2) L204; (3) L1356-1362, L218-222;
  (4) L1379-1384, L224-228; (5) L234, L969, L1404; (6) L1301, L1305, L214-216;
  (7) L1296-1300, L214, L1234; (8) L1200-1205, L210-214, L1234.
- Rulings used: R19 to R29 (= D-17 to D-26 and S-4, `docs/DEVIATIONS.md` L39-L48 and L84;
  approved in `docs/approvals/2026-12-19-phase4.md`). Routes PR-19 to PR-22
  (`docs/DEVIATIONS.md` L72-L75; approved in `docs/approvals/2026-12-19-routes.md`, fourth
  approval).
- Commits:
  - Freeze, the trusted statement base: 6657a91.
  - c8204f4 (route proposal), a029dc0 (seals anchors 1 and 2), 68ac164 (PR-20/PR-21 revised),
    839206e (seals anchors 3 to 8). The audited commit is 839206e (HEAD of main).
- Auditor: independent reviewer agent with a refute-first brief. It did not write any of the
  audited code, statements, rulings or routes.
  - It worked in its own worktree `/tmp/audit-p4/wt` at 839206e, sharing only `.lake/packages`
    (symlink to `/home/user/HRTLean/.lake/packages`).
  - It changed no file in `/home/user/HRTLean`. `git status --short` there was empty before and
    after, and all nine package checkouts are clean. No `lake update`, no commit, no push.
  - Mutation tests ran in the audit worktree only, and each was reverted with `git checkout`.
    After the last revert the worktree was clean and `lake build HRTLean` was rebuilt (rc=0).
  - At the end the worktree was removed with `git worktree remove --force /tmp/audit-p4/wt`.
    `git worktree list` then showed only `/home/user/HRTLean` (main, 839206e).
- Scratch files and logs:
  - `/tmp/audit-p4/tools/{hashes.py,textcmp.py,replay.sh,mutate.sh}`
  - `/tmp/audit-p4/scratch/{walk,walk_main,probe,mutax,axioms}.lean`
  - `/tmp/audit-p4/{build,build2}.log`, `/tmp/audit-p4/{abi.txt,abi.err,walk.out,axioms.out}`
  - `/tmp/audit-p4/{leanchecker.log,replay/*.log,probe.out,mut.out,mut.bak,modules.txt}`
  - `/tmp/audit-p4/fixprobe.log` (F3 fix check)
- Date: 2026-12-20.

## Verdicts

Axioms column: "std" = `propext`, `Classical.choice`, `Quot.sound` (exactly these three, for
the frozen export and for the provider export). Statement column: MATCH means draft text ==
frozen text (byte-identical), frozen type == provider type (`==` on `Expr`), and the source and
rulings spot-check agrees.

| # | Object | Module (`HRTLean.Frozen.`) | Source lines | Statement | Axioms | Result |
|---|---|---|---|---|---|---|
| 1 | M_0 = 0 for V_m | `HermiteM0` | L1404 | MATCH | std | PASS: PROVED |
| 2 | H¹ by weak derivatives | `MemH1IffLineDeriv` | L204 | MATCH | std | PASS: PROVED |
| 3 | Prop 5.3 (Thm D (2)) | `Prop53` | L1356-62, L218-22 | MATCH | std | PASS: PROVED |
| 4 | Cor 5.4 (Thm D (3)) | `Cor54` | L1379-84, L224-28 | MATCH | std | PASS: PROVED |
| 5 | Gaussian shift spans | `GaborSpanGaussOrder` | L234,L969,L1404 | MATCH | std | PASS: PROVED |
| 6 | Prop 5.2, 1/m sharp | `Prop52Sharp` | L1301, L1305, L214-16 | MATCH | std | PASS: PROVED |
| 7 | Prop 5.2 rate + Łoj. | `Prop52RateLoj` | L1296-1300, L214, L1234 | MATCH | std | PASS: REL. |
| 8 | Thm 5.1 + Łoj. | `Thm51Loj` | L1200-05, L210-14, L1234 | MATCH | std | PASS: REL. |

"REL." = PASS: PROVED relative to the frozen hypothesis `hL : LojasiewiczGradientInequality`
(R24/D-22). `hL` is a binder of the statement, not an axiom; it is the classical Łojasiewicz
gradient inequality for globally analytic φ on ℝⁿ, which is true (Evidence 7). Rows 7 and 8
must be reported as "proved relative to the external input" (D-22); see F2.

No BLOCKER, HIGH or MEDIUM finding. Three LOW findings (F1 documentation, F2 graph, F3
consumption of Lemma 2.2 through its provider export). All three are outside the frozen files and
fixable without touching any sealed anchor or re-sealing.

VERDICT: PASS

## Findings

- **F1. LOW (documentation).** `README.md` still lists the eight sealed anchors as
  "FROZEN, DRAFT_SORRY" at 839206e: `README.md:82` (memH1_iff_lineDeriv), `:85` (Thm 5.1 + Łoj.),
  `:87` (Prop 5.2 rate + Łoj.), `:88` (sharpness), `:89` (Prop 5.3), `:90` (Cor 5.4),
  `:91` (Gaussian-shift spans), `:92` (M_0 = 0). The manifest says SEALED for all eight.
  *Fix:* update the Phase 4 table (rows 7 and 8 as "PROVED relative to Łojasiewicz (R24)"),
  and record this audit.
- **F2. LOW (process, graph).** `graph/DEPGRAPH.md` has no Phase 4 nodes.
  - `FROZEN_ANCHORS` (`graph/DEPGRAPH.md:9`) lists only Phase 1 to 3 nodes.
  - The route rows cite nodes that do not exist in the graph: `prop:ellipsoid`,
    `eq:first-order` (PR-19, `docs/DEVIATIONS.md:72`), `thm:global`, `ext:lojasiewicz`
    (PR-20, `:73`), `prop:gauss-hausdorff`, `eq:hermite-coef` (PR-21, `:74`),
    `prop:gauss-hausdorff#sharp`, `rem:sharp` (PR-22, `:75`). `grep` for `prop:ellipsoid`,
    `thm:global`, `lojasiewicz`, `gauss-hausdorff` in the graph finds nothing.
  - D-22 (`docs/DEVIATIONS.md:44`) requires each `_of_lojasiewicz` anchor to be "reported as
    'proved relative to the external input' on its own graph node". The Phase 4 statement
    audit (`docs/audits/2026-12-19-phase4-statement-audit.md:270`) asked for separate `#loj`
    nodes, with `thm:global` and `prop:gauss-hausdorff` staying FROZEN_UNPROVED.
  - The linter cannot catch this: `proof_depgraph.py --check` passes with
    `--require-all-reachable` because the Phase 4 nodes are simply absent.
  - Effect: the seals are sound, but the graph does not yet show what they prove or that
    Theorem D (1) and the Prop 5.2 rate are still open. *Fix before Phase 4 closure:* add the
    Phase 4 nodes, the `#loj` nodes with relative status, `ext:lojasiewicz` as an EXTERNAL node,
    and the anchors to `FROZEN_ANCHORS`.
- **F3. LOW (consumption).** The Theorem 5.1 provider consumes Lemma 2.2 through its provider
  export, not the sealed frozen export.
  - `HRTLean/Provider/Thm51Loj.lean:21` has `public import HRTLean.Provider.Lemma22`, and
    `:77` calls `HRT.Provider.gramEig_le_sum_infDist_sq` explicitly. The file does not import
    `HRTLean.Frozen.Lemma22`, so the frozen `HRT.gramEig_le_sum_infDist_sq` is unreachable from
    it, and the closure of anchor 8 contains only the provider name (Evidence 5).
  - Whole-tree scan of the 60 manifest implementation exports, outside `HRTLean/Frozen/` and
    outside each export's own module: this is the only new (Phase 4) use of an anchor's provider
    export. The others are pre-existing (`tfShift_apply_ae` in Phase 1 `Infra` files,
    `gramEig_le_sum_infDist_sq` in `Provider/Cor49Ineq.lean:217`).
  - Not a soundness problem: Lemma 2.2 is sealed and was audited, and
    `type(HRT.gramEig_le_sum_infDist_sq) == type(HRT.Provider.gramEig_le_sum_infDist_sq)` (ABI
    and Phase 3 audit), with the frozen value equal to that provider term. Unlike the Phase 3
    case, no docstring here claims the frozen export is consumed.
  - Precedent: the same pattern in the Theorem 4.3 provider was graded MEDIUM in
    `docs/audits/2026-12-19-prop42-thm43-seal-audit.md` (F1, with false documentation claims)
    and fixed. Graded LOW here because there is no false claim and the anchor's graph node does
    not exist yet (F2); once that node says it consumes `lem:kyfan`, the term should match.
  - *Fix (checked):* add `public import HRTLean.Frozen.Lemma22` and write
    `_root_.HRT.gramEig_le_sum_infDist_sq` at `:77`. In the worktree this built
    (`lake build HRTLean.Frozen.Thm51Loj`, rc=0, 37 s, `/tmp/audit-p4/fixprobe.log`) and the
    guard reported GUARD OK; then reverted. Only a provider file changes; no re-seal needed.
- **F4. INFO (tooling).** The orchestrator's `stmt_check.py` was not run; its driver does not
  compile on Lean 4.37.1 (known from the Phase 2 closure audit). Substitutes, all passed:
  (a) frozen text == approved draft text, byte for byte, for all ten Phase 4 theorems and the
  four new definition bodies; (b) elaborated frozen type `==` provider type for all eight;
  (c) frozen value == `HRT.Provider.<name>` applied to the binders in order (kernel walk);
  (d) `compute_abi.py` reproduces all 60 ABI hashes.
- **F5. INFO (unused hypotheses).** Providers ignore some hypotheses. All statements stay true
  without them, so this is harmless; the frozen statements are as approved.
  - Prop 5.3: `_hd`, `_hf` (`HRTLean/Provider/Prop53.lean:145`).
  - Thm 5.1 + Łoj.: `_hκ1 : κ < 1` (`HRTLean/Provider/Thm51Loj.lean:508`) and the
    `(exceptionalSet f V).Nonempty` binder `_` (`:528`).
  - Prop 5.2 rate + Łoj.: the nonempty binder `_` (`HRTLean/Provider/Prop52RateLoj.lean:223`).
    (If E = ∅ then E_ε is eventually empty, so d_H(∅, ∅) = 0.)
  - `hL` is used: `HRTLean/Infra/Lojasiewicz.lean:208` applies it inside
    `eventually_fderiv_ne_zero_of_lojasiewicz` (`:199`), called from
    `Provider/Thm51Loj.lean:583` and `Provider/Prop52RateLoj.lean:245`. It is used only to get
    "∇φ ≠ 0 near a zero z₀, off the zero set". Nothing derives `False` from it.
- **F6. INFO (layering).** Providers use helper lemmas that live in other providers' modules
  (not registered exports). All those modules belong to sealed anchors, the guard allows it, and
  no sorry or draft name reaches any sealed closure.
  - `Provider/Cor54.lean:10` imports `Provider.Prop53` and uses the helper
    `prop53_of_differentiableAt` (`:81`).
  - `Provider/GaborSpanGaussOrder.lean:14` imports `Provider.Cor54` (helpers
    `cor54_of_differentiableAt` and the like).
  - `Provider/Thm51Loj.lean` uses `HRT.Provider.le_gramEig_last_of_riesz` (`:74`, defined at
    `Provider/Prop46.lean:44`), `HRT.Provider.card_filter_le_val` (`:80`,
    `Provider/Cor49Ineq.lean:163`), `HRT.Provider.exists_pos_le_dist` (`:492`,
    `Provider/Prop46.lean:443`). The registered export `gramEig_le_sum_infDist_sq` at `:77` is F3.
- **F7. INFO (process timing).** a029dc0 (anchors 1 and 2) was committed at 04:11 UTC on
  2026-12-20, before the route approval (23:45 ET on 2026-12-19 = 04:45 UTC on 2026-12-20).
  Neither anchor has a source proof to deviate from (a companion of a definition, and a remark),
  and the commit says no route row is needed. 839206e (05:02 UTC) is after the approval.
- **F8. INFO (tooling gaps found by mutation).**
  - `native_decide` added to `Provider/Prop53.lean`: `check_frozen_anchors.py` reports
    GUARD OK (rc=0), and so do `check_lean_modules.py` and `check_duplicate_names.py`. The
    axiom check would catch it (`Lean.ofReduceBool`).
  - `set_option maxHeartbeats 0` in `Provider/Thm51Loj.lean`: GUARD OK (rc=0).
  - A wrong `FROZEN_MANIFEST` pin in the graph passes `proof_depgraph.py --check`; it fails
    only with `--source-root .` (rc=1, "FROZEN_MANIFEST sha256 does not match"). The pin is
    correct at 839206e.
- **F9. INFO.** The independent walk flags two core opaque constants in every closure,
  `String.Internal.append` and `Lean.opaqueId`. They are core definitions, not axioms, and
  add nothing to the axiom set.
- **F10. INFO (wording).** Provider docstrings say "scratch form of the frozen statement"
  (`Provider/Prop52Sharp.lean:264`, `Provider/GaborSpanGaussOrder.lean:214`). Out of date only.
- **F11. INFO (pre-existing).** `Frozen/Defs/Modulation.lean:5` imports `Infra/Character.lean`,
  which no `definition_closure` hash covers. Known since Phase 1
  (`docs/audits/2026-12-19-cor36-phase1-seal-audit.md:70`). The file holds only theorems,
  is unchanged since bea2169, and the frozen definition bodies are hash-pinned.
- **F12. INFO (source lines).** The `HermiteM0` docstring cites l.1405; the manifest uses
  L1404. The approval records this (`docs/approvals/2026-12-19-phase4.md:49`).
- **F13. INFO (scope of the non-vacuity check).** Non-vacuity was proved in Lean for
  Prop 5.3 and Cor 5.4 (Evidence 7). Anchors 1, 5 and 6 have only `d ≥ 1`, `m ≥ 2` and
  `#Λ ≥ 2` as hypotheses; anchor 2 is an `↔` with no hypothesis. For anchor 7, anchor 6 itself
  gives, in Lean, a V with finrank m and E(g_d,V) ≠ ∅. For anchor 8, f = g_d satisfies the
  window hypothesis on paper (|V_g g(w)| = e^{-π|w|²/2} ≥ κ on ‖w‖ ≤ r for small κ); this was
  not formalized. For 7 and 8 the truth of `hL` is classical mathematics, not formalized here
  (that is R24's choice), so these two are proved relative to it.

## Evidence

### 1. Seal diff, hashes, manifest

- `git diff 6657a91 839206e` on the eight frozen files: one line each, `by sorry` →
  `by exact HRT.Provider.<name> <binders>`. File history: 6657a91 plus the seal commit only
  (a029dc0 for anchors 1 and 2, 839206e for 3 to 8).
- Seal bodies (each one line; limits 3 lines, 240 bytes):

| # | Body after `by exact HRT.Provider.<name>` | Bytes |
|---|---|---|
| 1 | `hm` | 60 |
| 2 | `f` | 46 |
| 3 | `hd f hf hH1 hx hm V hV z₀ hz₀ hM` | 94 |
| 4 | `hd f hf hH1 hx hm V hV hE hM` | 91 |
| 5 | `hd Λ hΛ` | 93 |
| 6 | `hd hm` | 82 |
| 7 | `hL hd hm` | 93 |
| 8 | `hL hd hm hr hκ0 hκ1` | 97 |

- Explicit binders in order in every body (implicit `{d}`, `{m}`, `{r κ}` omitted, as the
  guard requires).
- Independent hash recomputation from git blobs (`/tmp/audit-p4/tools/hashes.py`):
  - 6657a91: 60 ok, 0 bad (50 SEALED, 10 DRAFT_SORRY).
  - a029dc0: 60 ok (52 SEALED, 8 DRAFT_SORRY).
  - 839206e: 60 ok (58 SEALED, 2 DRAFT_SORRY: `Thm51`, `Prop52Rate`).
  - Prefix hashes of the eight anchors are identical across the three commits.
- Manifest diff 6657a91..839206e: exactly eight `"state": "DRAFT_SORRY"` → `"SEALED"` lines.
- Manifest sha256 `c28910ad…5c0f0d` equals the pin at `graph/DEPGRAPH.md:10`. The graph diff
  since the freeze is only that pin line.
- Unchanged since 6657a91: all `Frozen/Defs/*`, `scripts/`, `source/`, `lakefile.toml`,
  `lake-manifest.json`, `lean-toolchain`.

### 2. Guards (worktree, 839206e)

| Command | Output | rc |
|---|---|---|
| `check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json` | `GUARD OK` | 0 |
| `check_lean_modules.py --root .` | `PASS (116 Lean files)` | 0 |
| `check_duplicate_names.py --root . --library HRTLean` | `PASSED (115 files)` | 0 |
| `proof_depgraph.py --db graph/DEPGRAPH.md --check` | silent | 0 |
| same, with `--source-root . --require-all-reachable` | silent | 0 |

Guard mutations (`/tmp/audit-p4/tools/mutate.sh`, each reverted with `git checkout`):

| Mutation | Result |
|---|---|
| Seal body of anchor 8 without `hκ1` | GUARD FAILED rc=1 |
| Binders swapped | GUARD FAILED rc=1 |
| `by simpa using …` body | GUARD FAILED rc=1 |
| Body naming another provider export | GUARD FAILED rc=1 |
| Manifest state set back to DRAFT_SORRY | GUARD FAILED rc=1 |
| Anchor 8 exponent `1 / (m ^ 2)` → `1 / m` | GUARD FAILED rc=1 (prefix) |
| Anchor 3 `ε ^ (2 * d)` → `ε ^ d` | GUARD FAILED rc=1 (prefix) |
| `LojasiewiczGradientInequality`: `θ < 1` → `θ ≤ 1` | GUARD FAILED rc=1 (def hash) |
| `hermiteSpan`: `k < m` → `k ≤ m` | GUARD FAILED rc=1 (def hash) |
| Docstring edit in a frozen file | GUARD FAILED rc=1 |
| `theorem junk : False := sorry` in `Infra/Lojasiewicz.lean` | GUARD FAILED rc=1 |
| `axiom` in `Infra/ExcDist.lean` | GUARD FAILED rc=1 |
| `Provider/Prop52RateLoj` imports `Frozen.Prop52Rate` | GUARD FAILED rc=1 |
| `Provider/Thm51Loj` imports `Provider.Thm51` | GUARD FAILED rc=1 |
| `Infra/ExcDist` imports `Frozen.Thm51` | GUARD FAILED rc=1 |
| A provider imports its own frozen anchor | GUARD FAILED rc=1 |
| Implementation export renamed in the manifest | GUARD FAILED rc=1 |
| Duplicate public name | dup-names FAILED rc=1 |
| `native_decide` in `Provider/Prop53` | GUARD OK rc=0 (F8) |
| `set_option maxHeartbeats 0` in `Provider/Thm51Loj` | GUARD OK rc=0 (F8) |
| Graph `FROZEN_MANIFEST` pin changed | `--check` rc=0; with `--source-root .` rc=1 (F8) |

### 3. Build

- `lake build HRTLean` in the worktree: rc=0, 18679 jobs, 2m32s (`/tmp/audit-p4/build.log`).
- Exactly two `declaration uses 'sorry'` warnings: `Frozen/Thm51.lean:31:8` and
  `Frozen/Prop52Rate.lean:30:8` (the allowlisted open anchors). 11 other warnings, all in
  pre-existing Phase 1 to 3 files; none in a Phase 4 file.
- Every Phase 4 file has lines of at most 100 characters.
- Lean mutations (reverted, then rebuilt clean, `/tmp/audit-p4/build2.log`):
  - (A) Main proof in `Provider/Thm51Loj.lean` replaced by `sorry`: the build succeeds with a
    sorry warning at `:507`; `#print axioms HRT.hausdorffEDist_effExceptionalSet_le_of_
    lojasiewicz` then includes `sorryAx`; the guard fails (unauthorized sorry).
  - (B) `Frozen/Prop53.lean`: `ε ^ (2 * d)` → `ε ^ d`: build fails, "Type mismatch" at
    `Frozen/Prop53.lean:47:5`.
  - After the reverts: `lake build HRTLean` rc=0 with the same two sorry warnings, and the
    axioms are back to std.

### 4. ABI

`scripts/compute_abi.py` (5m34s, rc=0; `/tmp/audit-p4/abi.txt`): 60 of 60 hashes equal the
manifest. Phase 4 examples: anchor 8 `bdbbc47d…985325`, anchor 3 `e00f1f2c…02fc91`,
anchor 1 `5518fa5f…846ee8`, anchor 7 `2c7be5f8…2c2aaa`, anchor 4 `50352d4b…84f0d7`.

### 5. Axioms

- `#print axioms` (`/tmp/audit-p4/axioms.out`): the eight frozen exports, the eight provider
  exports, `LojasiewiczGradientInequality`, `memH1`, `ellipsoid`, `hermiteSpan`,
  `finrank_hermiteSpan`: all `[propext, Classical.choice, Quot.sound]`.
- Independent walk (`/tmp/audit-p4/scratch/walk_main.lean`, `importModules … (loadExts :=
  false)`, values read with `value? (allowOpaque := true)`; `/tmp/audit-p4/walk.out`):
  - 833951 constants; 1163 declared in HRTLean; none is an axiom, opaque, unsafe or partial.
  - All 16 closures have exactly the three standard axioms. No `sorryAx`, no draft name, no
    `Lean.ofReduceBool`, no `Thm51`/`Prop52Rate` constant in any sealed closure.
  - frozen type `==` provider type: true for all eight.
  - Each frozen value is exactly the provider export applied to the bound variables, e.g.
    `HRT.Provider.hausdorffEDist_effExceptionalSet_le_of_lojasiewicz d hL hd m hm r κ hr hκ0
    hκ1`.
  - Only flags: `String.Internal.append`, `Lean.opaqueId` (core opaque, F9).
  - Closure sizes (constants / HRT constants): 1: 50808/128; 2: 56848/15; 3: 61480/181;
    4: 65282/267; 5: 59721/314; 6: 57610/191; 7: 65655/226; 8: 60851/277.
  - Controls: `sorryAx` → `[sorryAx]`; `Nat.add` → `[]`; a nonexistent name → reported
    missing; `HRT.hausdorffEDist_effExceptionalSet_le` and `…_gaussWin_le` → include `sorryAx`.
- Consumption (watched names found in the closures):
  - 8: `Loj.eventually_fderiv_ne_zero_of_lojasiewicz`, `exists_zero_mem_connectedComponentIn`,
    `dist_le_of_isPreconnected_of_cover`, `ExpInt.analyticOnNhd_integral_mul_exp`,
    `ExcDist.eventually_effExceptionalSet_subset`, `ExpSum.expSum_lower_bound`,
    `HRT.Provider.gramEig_le_sum_infDist_sq`, `le_gramEig_last_of_riesz`,
    `LojasiewiczGradientInequality`.
  - 7: the `Loj` lemmas, `ExpInt`, and the frozen `HRT.effExceptionalSet_gaussWin_cover_volume`
    (Thm 4.3).
  - 3: `Shape.tendsto_and_isEquivalent_of_sandwich`, `volume_ellipsoid`,
    `differentiableAt_tfShift_add_of_memSobolev`, `hasFDerivAt_tfShift`,
    `memLp_norm_mul_fourier`.
  - 4: `prop53_of_differentiableAt`, `cor54_of_differentiableAt`, `exceptionalSet_encard_le`.
  - 5: the frozen `exceptionalSet_gaborSpan_gaussWin` (Prop 5.5), `norm_gaussWin`, the `Shape`
    helpers.
  - 6: `exceptionalSet_encard_le`, `infDist_tfShift_axisPt_le`.
  - 1: `Gauss.hasFDerivAt_tfShift_gaussWin`. 2: `smulLeftCLM_toTemperedDistribution`.

### 6. Kernel replay

- `lake env leanchecker <Module>` for each of the 115 modules under `HRTLean/` (never
  `--fresh`, never the root `HRTLean`), Phase 4 modules first, one job at a time
  (`/tmp/audit-p4/tools/replay.sh`, logs in `/tmp/audit-p4/replay/`): rc=0 for 115 of 115,
  558 s in total, 4 to 7 s per Phase 4 module.
- `leanchecker -v HRTLean.Provider.Thm51Loj` prints "replaying …". Control: a nonexistent
  module gives rc=1 ("Could not find any oleans").

### 7. Statement fidelity and non-vacuity

- Text: frozen text from docstring to `:=` is byte-identical to the approved draft for all ten
  Phase 4 theorems; the bodies of `LojasiewiczGradientInequality`, `hermiteSpan`, `memH1`,
  `ellipsoid` equal the draft too (`/tmp/audit-p4/tools/textcmp.py`).
- Spot-check against the source and rulings (five-bin binder analysis; 0 EXCESS for every
  anchor; `hL` is RULED under R24, the standing assumptions `d ≥ 1`, `‖f‖ = 1`, H¹, |x|f ∈ L²,
  `m ≥ 2` are RULED under R29):
  - 8 (L1200-1205): `C(d,m,r,κ)` is chosen before `∀ f`, and `ε₀(f,V)` after; exponent
    `1/m²`; window condition `κ ≤ |V_f f(w)|` on `‖w‖ ≤ r`.
  - 7 (L1296-1300): `C` before `∀ V`; exponent `1/m`; E ≠ ∅ as hypothesis.
  - 6 (L1301, L1305; R26): ∃ V of dimension m with E ≠ ∅ and `c ε^{1/m} ≤ d_H` for small ε.
  - 3 (L1356-1362; R21, R22, R23): "∃ ρ > 0, ∀ U ∈ 𝓝 0, U ⊆ ball 0 ρ", rescaled sets → `K_M`
    in `hausdorffEDist`, volume `~[𝓝[>] 0]` with ω_{2d}, (det M)^{-1/2}, ε^{2d}.
  - 4 (L1379-1384; R22): `∑ᶠ z₀ ∈ E`, same normalization.
  - 5 (R27): `cε ≤ d_H ≤ Cε` for small ε, and the volume asymptotics with a sum over Λ.
  - 1 (R28): `0 ∈ E(g_1, V_m)`, differentiability at 0, `M_0 = 0`.
  - 2 (R19): `memH1 f ↔ ∀ j, ∂_{e_j} f ∈ L²` as tempered distributions.
- `LojasiewiczGradientInequality` (`Frozen/Defs/Lojasiewicz.lean`, unchanged since freeze):
  for every n and every φ analytic on all of ℝⁿ and every zero x₀, ∃ c > 0, θ ∈ (0,1) with
  `c |φ x|^θ ≤ ‖Dφ x‖` near x₀. This is the classical theorem (Łojasiewicz 1963); n = 0 and
  φ ≡ 0 are trivially fine. It is not refutable and no provider derives `False` from it.
- Non-vacuity probe (`/tmp/audit-p4/scratch/probe.lean`, `lake env lean`, rc=0, std axioms;
  `/tmp/audit-p4/probe.out`):
  - `memLp_norm_mul_gaussWin` (|x| g_d ∈ L²), `fourier_gfun` (𝓕 g_d = g_d),
    `integrable_gfun`, `memH1_gaussWin` (every d).
  - `prop53_nonvacuous`: frozen Prop 5.3 applied at f = g_1, V = span{g_1, π(z₁) g_1}
    (finrank 2), z₀ = 0, positive definiteness from the frozen Prop 5.5.
  - `cor54_nonvacuous`: frozen Cor 5.4 fully applied in the same setting.

### 8. Route compliance (PR-19 to PR-22)

- PR-19 (anchor 3): derivative of z ↦ π(z₀+z)f via the Fourier side
  (`Infra/TFShiftDeriv.lean`, `Infra/SobolevFourier.lean`); ellipsoid sandwich through
  S = M^{1/2} (`Infra/Ellipsoid.lean`, `Shape.tendsto_and_isEquivalent_of_sandwich`).
- PR-20 (anchor 8): h = squared distance in L²(B_r); constants ε₁ = √(β(1)/(2K(m²+1))),
  K = 4(vol(B_r)+1), C = 2m² ε₁^{-1/m²}, as in the revised row; κ < 1 unused (F5).
- PR-21 (anchor 7): φ(z) = dist(π(z)g_d, V)² analytic via `ExpInt`; C = 2m ε₀^{-1/m} via the
  frozen Thm 4.3.
- PR-22 (anchor 6): witness span{x_1^k g_d : k < m}, c = A^{-1/m}.
- The route text is unchanged between 68ac164 and 839206e except Status → RULED. Approval
  time and commit times: see F7.

### 9. Hygiene

- `git -C /home/user/HRTLean status --short`: empty at the start and at the end.
- All nine package checkouts clean; no `lake update`.
- Worktree `/tmp/audit-p4/wt` clean after the last mutation revert, then removed.

## Memory

Memory was not consulted. Nothing in this report comes from memory.

VERDICT: PASS

## Resolution of findings (after the audit, by the orchestrator)

The audit ran at 839206e. The follow-up commit changes no frozen file and no manifest entry, so
the audited statements, prefix/suffix hashes and ABI hashes are unchanged.

- F1 (README): the Phase 4 table now reads PROVED for the six unconditional seals and "PROVED
  relative to Łojasiewicz (hypothesis `hL`, R24)" for anchors 7 and 8; this audit is linked.
- F2 (graph): `graph/DEPGRAPH.md` now has the Phase 4 nodes. The 11 Phase 4 theorem anchors are
  graph roots and `FROZEN_ANCHORS` (`thm:global`, `thm:global#loj`, `prop:gauss-hausdorff`,
  `prop:gauss-hausdorff#loj`, `prop:gauss-hausdorff#sharp`, `prop:ellipsoid`,
  `cor:total-volume`, `sec5.2#gauss-shift-order`, `sec5.2#hermite-M0`, `sec1#H1-weak`,
  `sec5.2#Vm-dim`). `ext:lojasiewicz` is an EXTERNAL node. `thm:global` and
  `prop:gauss-hausdorff` are `FROZEN_UNPROVED` and depend on it; the two `#loj` nodes are
  separate anchors with `LEAN_STATUS: PROVED_RELATIVE`, reached through the Lean route nodes
  `thm:global#l2ball` (PR-20) and `prop:gauss-hausdorff#analytic` (PR-21). Route nodes for PR-19
  and PR-22 and the printed source routes are added; `eq:first-order` is marked
  REPLACED_BY_ROUTE. `proof_depgraph.py --check --source-root . --require-all-reachable` passes
  (92 nodes, 33 frozen anchors, 165 edges). Topology is still PROPOSED (not independently
  reviewed), as for Phases 1 to 3.
- F3 (consumption): `HRTLean/Provider/Thm51Loj.lean` now imports `HRTLean.Frozen.Lemma22` and
  calls `_root_.HRT.gramEig_le_sum_infDist_sq`, the sealed frozen export.
- F10: the two "scratch form" docstrings are reworded.
- Not changed: F4 (the skill's StmtCheckDriver still does not compile on Lean 4.37.1), F6
  (helper lemmas shared between providers), F8 (guard gaps for `native_decide` and
  `maxHeartbeats` in providers; the axiom check still covers `native_decide`), F11
  (pre-existing Character.lean closure gap), F12 (docstring line citation, recorded at freeze).
- Checks after the fix: `lake build HRTLean` (only the two allowlisted `sorry` warnings), the
  frozen-anchor guard, module and duplicate-name checks, the graph check above, `#print axioms`
  for all eight anchors (exactly propext, Classical.choice, Quot.sound), and leanchecker on
  `Provider.Thm51Loj`, `Provider.Prop52Sharp`, `Provider.GaborSpanGaussOrder` and
  `Frozen.Thm51Loj` (all rc=0).
