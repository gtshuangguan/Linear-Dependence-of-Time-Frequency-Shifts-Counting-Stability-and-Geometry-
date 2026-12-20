# Elaboration report, 2026-12-20, after the cleanup pass

Elaboration test #2 of the code cleanup (lean-elaboration-test skill). It measures commit
`d7cd059`, after seven performance-only changes made with the lean-elaboration skill, and
compares it with test #1 (`ELABORATION_REPORT_2026-12-20-before.md`, commit `ce45593`).

**Result.** The seven edited files build 22% faster in the full build (109 s → 85 s of logged
time, median; 20% after correcting for host speed). In single-file A/B timing six of them got
9–40% faster (Thm51Loj 15.9 s → 9.6 s); the seventh, TFShiftDeriv, saves typeclass CPU but not
wall time. The whole clean build moved from 3:18.6 to 3:12.1 median wall and 679 s to 662 s
logged CPU, which is inside this host's run-to-run noise: the 151 unchanged files alone summed
to anywhere between 525 s and 685 s across runs. No statement changed: frozen files and the manifest are
byte-identical to `551cf7f`, the ABI matches 60/60, and the trust-base replay passes.

## 1. Setup and provenance

| Item | Value |
|---|---|
| Commit measured | `d7cd059` (clean tree) |
| Compared with | `ce45593` (test #1) |
| Runs | 3 clean rebuilds of `d7cd059`, alternated with 2 of `ce45593` in one sequence, 19:30–19:47 UTC: after, before, after, before, after |
| Host, toolchain, timing tool, target | as in test #1 (4 vCPU Xeon @ 2.10 GHz; Lean 4.37.1; GNU `/usr/bin/time -v`; `lake build`) |
| Co-running load | none |
| Upstream compiles | none |

The alternation is deliberate: test #1 showed host drift larger than the expected effect, so
the comparison rests on runs taken minutes apart in alternating order, plus the three earlier
test #1 runs.

## 2. Size snapshot

| Scope | Files | Lines before | Lines after |
|---|---|---|---|
| Whole tree | 159 | 45,248 | 45,267 |
| `HRTLean/Infra` | 21 | 5,750 | 5,762 |
| `HRTLean/Provider` | 35 | 6,060 | 6,067 |
| `HRTLean/Frozen`, `vendor/PaperLib`, `scripts` | | unchanged | unchanged |

The cleanup added 19 lines (direct steps are a little longer than `nlinarith`, and the
instance cache has a docstring). Non-module files: 0.

## 3. Headline

| | Before, `ce45593` (5 runs, median) | After, `d7cd059` (3 runs, median) |
|---|---|---|
| Wall clock (range) | 3:18.6 (3:13.2–3:45.6) | 3:12.1 (3:03.3–3:15.2) |
| User CPU (range) | 652 s (625–762) | 626 s (577–654) |
| System CPU | 66 s | 64 s |
| %CPU | 357–371% | 348–369% |
| Logged CPU (range) | 679 s (658–812) | 662 s (606–694) |
| Implied parallelism | 3.46 | 3.45 |
| Peak RSS | 2.75 GB | 2.67 GB |
| Jobs / own modules | 20,110 / 158 | 20,110 / 158 |
| Logged CPU per line | 15.0 ms | 14.7 ms |
| Files ≥10 s / ≥20 s / ≥30 s / ≥40 s | 10 / 2 / 0 / 0 | 10 / 1 / 0 / 0 |

Alternating runs, in order: after 3:15.2, before 3:13.6, after 3:12.1, before 3:13.2,
after 3:03.3. The whole-build difference is not distinguishable from noise.

**Where the change is visible.** Per run, the logged time of the seven edited files against
everything else:

| | Seven edited files (s) | All other 151 files (s) |
|---|---|---|
| Before, 5 runs: median (range) | 109.1 (102.4–127.0) | 564.5 (555.8–685.0) |
| After, 3 runs: median (range) | 85.0 (80.6–88.0) | 577.2 (525.1–605.9) |

The edited files' share of the build fell from 0.185 to 0.147 of the rest (−20.6%), with no
overlap between the before and after ranges.

## 4. Build health

Exit 0, 0 errors, 0 `sorry`, 21 warnings (all vendored, unchanged). No upstream compile, no
`maxHeartbeats` override. Seal checks on `d7cd059`: `check_frozen_anchors.py` OK,
`check_lean_modules.py` PASS (159 files), `check_duplicate_names.py` PASSED, graph gate
(`--require-reviewed --require-complete-coverage --require-all-reachable`) exit 0,
`compute_abi.py` 60/60 matching the manifest pins, `check_trust_base.py --replay` (section 11).

## 5. Heavy tail, top 30 (median Lake time per file)

| # | Module | Lines | Before (s) | After (s) | Δ (s) |
|---|---|---|---|---|---|
| 1 | HRTLean.Infra.GaussProp55 * | 646 | 22.0 | 15.0 | −7.0 |
| 2 | PaperLib…NoetherianFactor | 1,054 | 21.0 | 20.0 | −1.0 |
| 3 | HRTLean.Provider.Thm51Loj * | 683 | 21.0 | 14.0 | −7.0 |
| 4 | HRTLean.Infra.TFShiftDeriv * | 464 | 16.0 | 15.0 | −1.0 |
| 5 | HRTLean.Provider.Prop48 * | 578 | 15.0 | 11.0 | −4.0 |
| 6 | HRTLean.Provider.Thm35 * | 281 | 14.0 | 12.0 | −2.0 |
| 7 | PaperLib…UniformWeierstrass | 984 | 12.0 | 14.0 | +2.0 |
| 8 | HRTLean.Infra.Ellipsoid * | 471 | 11.0 | 10.0 | −1.0 |
| 9 | PaperLib…StrongOMinimality | 1,491 | 10.0 | 10.0 | 0.0 |
| 10 | HRTLean.Provider.Prop52RateLoj | 289 | 10.0 | 10.0 | 0.0 |
| 11 | HRTLean.Provider.Prop46 | 536 | 9.7 | 10.0 | +0.3 |
| 12 | HRTLean.Infra.StftDecay | 251 | 9.6 | 8.5 | −1.1 |
| 13 | HRTLean.Infra.Gabor * | 203 | 9.6 | 7.0 | −2.6 |
| 14 | HRTLean.Provider.Prop52Sharp | 369 | 9.1 | 7.5 | −1.6 |
| 15 | HRTLean.Provider.Prop53 | 163 | 9.1 | 8.8 | −0.3 |
| 16 | PaperLib…DefinableCalculus | 1,418 | 8.6 | 6.6 | −2.0 |
| 17 | HRTLean.Infra.Moyal | 407 | 8.5 | 8.9 | +0.4 |
| 18 | HRTLean.Infra.ExpSum | 735 | 8.0 | 6.5 | −1.5 |
| 19 | HRTLean.Infra.GaussGram | 588 | 7.8 | 7.5 | −0.3 |
| 20 | HRTLean.Provider.HermiteM0 | 67 | 7.5 | 6.4 | −1.1 |
| 21 | PaperLib…AnalyticCubeSkolem | 1,244 | 7.4 | 6.8 | −0.6 |
| 22 | HRTLean.Provider.Prop31 | 198 | 7.2 | 8.2 | +1.0 |
| 23 | HRTLean.Infra.TFShift | 219 | 7.1 | 6.2 | −0.9 |
| 24 | HRTLean.Provider.Prop41 | 210 | 6.9 | 7.0 | +0.1 |
| 25 | HRTLean.Infra.GaussSharp | 325 | 6.9 | 6.4 | −0.5 |
| 26 | HRTLean.Provider.Thm33 | 153 | 6.8 | 6.2 | −0.6 |
| 27 | HRTLean.Infra.ExpIntegral | 170 | 6.6 | 5.4 | −1.2 |
| 28 | HRTLean.Infra.GaussUpper | 305 | 6.6 | 6.5 | −0.1 |
| 29 | PaperLib…LocalMonotonicity | 903 | 6.5 | 7.2 | +0.7 |
| 30 | PaperLib…LojasiewiczExponent | 961 | 6.3 | 5.7 | −0.6 |

\* edited in the cleanup pass. Unedited files moved by up to ±2 s (vendored
`UniformWeierstrass` +2.0, `DefinableCalculus` −2.0), which is the noise floor for single files.

## 6. Logged CPU by group (median)

| Group | Files | Before (s) | After (s) | Δ |
|---|---|---|---|---|
| HRTLean.Provider | 35 | 205.9 | 192.2 | −13.7 (−7%) |
| HRTLean.Infra | 21 | 147.8 | 135.2 | −12.6 (−9%) |
| PaperLib.Analysis (unchanged) | 20 | 115.0 | 116.5 | +1.5 (+1%) |
| HRTLean.Frozen (unchanged) | 35 | 89.2 | 98.6 | +9.4 (+11%) |
| PaperLib.ModelTheory (unchanged) | 21 | 60.7 | 62.0 | +1.3 (+2%) |
| HRTLean.Frozen.Defs (unchanged) | 25 | 59.1 | 56.0 | −3.1 (−5%) |
| HRTLean facade | 1 | 1.7 | 1.7 | 0 |

The two edited groups fell by 7–9%; unchanged groups moved between −5% and +11%, which is
run-to-run noise (their source did not change).

## 7. Own-file profiles, before → after (warm, serial, one run each)

`lake env lean --profile`; phase times in seconds, summed over elaboration threads.

| File | Wall | Typeclass | Tactic interpretation | Tactic execution | Kernel | Import | Dominant after |
|---|---|---|---|---|---|---|---|
| Thm51Loj * | 18.4 → 9.0 | 7.9 → 7.0 | 7.8 → 2.0 | 4.1 → 2.1 | 1.8 → 1.7 | 1.5 → 1.1 | typeclass |
| GaussProp55 * | 12.9 → 11.3 | 8.8 → 9.8 | 7.6 → 4.9 | 4.0 → 3.0 | 1.6 → 1.6 | 1.2 → 1.1 | typeclass |
| Prop48 * | 10.4 → 6.9 | 5.8 → 4.8 | 3.7 → 1.6 | 2.0 → 1.8 | 1.0 → 0.8 | 1.2 → 1.1 | typeclass |
| Thm35 * | 9.8 → 6.3 | 5.3 → 4.6 | 2.9 → 0.5 | 1.2 → 1.1 | 0.9 → 0.7 | 1.3 → 1.1 | typeclass |
| TFShiftDeriv * | 9.6 → 8.5 | 11.9 → 8.6 | 1.1 → 1.0 | 2.4 → 2.2 | 1.6 → 1.4 | 1.5 → 1.0 | typeclass |
| Ellipsoid * | 6.3 → 5.7 | 2.7 → 2.5 | 3.2 → 2.5 | 1.0 → 1.0 | 0.5 → 0.5 | 1.2 → 1.1 | interpretation |
| Gabor * | 6.3 → 4.8 | 3.4 → 3.2 | 1.4 → 0.5 | 0.8 → 0.7 | 0.6 → 0.5 | 1.4 → 1.1 | typeclass |
| Prop52RateLoj | 6.2 → 5.9 | 3.5 → 3.5 | 0.8 → 0.7 | 1.3 → 1.2 | 1.1 → 0.9 | 1.1 → 1.1 | typeclass |
| Prop46 | 6.0 → 6.2 | 4.2 → 4.6 | 2.0 → 2.3 | 1.6 → 1.7 | 0.6 → 0.7 | 1.1 → 1.2 | typeclass |
| StftDecay | 5.2 → 5.4 | 2.5 → 2.8 | 0.6 → 0.6 | 0.7 → 0.8 | 0.5 → 0.5 | 1.1 → 1.3 | typeclass |
| PaperLib NoetherianFactor | 14.3 → 13.8 | 2.6 → 2.7 | 3.5 → 3.5 | 16.7 → 15.6 | 0.5 → 0.5 | 0.5 → 0.5 | tactic execution |
| PaperLib UniformWeierstrass | 8.7 → 8.5 | 3.1 → 3.1 | 2.9 → 2.7 | 3.7 → 3.8 | 0.7 → 0.6 | 0.6 → 0.5 | tactic execution |

\* edited. The first after-run of GaussProp55 read 24.7 s (cold page cache right after the clean
rebuild, with the same phase times); the table uses the next run, 11.3 s (a third read 11.4 s).
Unedited files moved by under 0.5 s.

## 8. The cleanup pass (lean-elaboration skill)

One intervention per commit, perf-only, each measured on the file with warm serial
`lake env lean --profile` (median of 3 runs, or interleaved pairs), kept only if the targeted
phase fell by at least 2 s or 10%.

| Commit | File | Lever | Change | Measured (A → B) | Kept |
|---|---|---|---|---|---|
| `2aa11dd` | Provider/Thm51Loj | nlinarith elimination | 4 calls → `linarith` or a direct `mul_le_mul…` term | wall 15.9 → 9.6 s; interpretation 6.4 → 2.1 s | yes |
| `3674cbb` | Infra/GaussProp55 | nlinarith elimination | 7 calls in `norm_rem_sq_le` → `linarith` with one product, `pow_le_of_le_one`, `mul_le_of_le_one_left`, `one_le_mul_of_one_le_of_one_le` | wall 12.3 → 11.2 s; interpretation 7.3 → 4.6 s | yes |
| `7d7a185` | Provider/Thm35 | nlinarith elimination | `1 < m * m` from `Nat.mul_le_mul hm hm` | wall 9.2 → 6.5 s; interpretation 2.8 → 0.5 s | yes |
| `d7a87f0` | Provider/Prop48 | nlinarith elimination | `T = 0` by chaining the three bounds and `le_of_mul_le_mul_left` | wall 9.5 → 7.0 s; interpretation 3.6 → 1.6 s | yes |
| `ca93307` | Infra/TFShiftDeriv | head-class instance cache | top-level `ContinuousSMul ℝ (Rd d)`, `ContinuousSMul ℝ (L2 d)`, `ContinuousSMul ℂ (L2 d)` instances (`inferInstance`) | 4 interleaved pairs: typeclass 14.7–16.2 → 11.5–12.2 s (−24%); wall −0.3 s, inside noise | yes (phase rule) |
| `df65c98` | Infra/Ellipsoid | nlinarith elimination | 5 calls → `linarith` (two with one product hint) or `mul_le_of_le_one_right` | wall 8.1 → 6.8 s; interpretation 4.4 → 3.1 s | yes |
| `d7cd059` | Infra/Gabor | nlinarith elimination | `nlinarith [h]` → `linarith [h]` (the hint already made it linear) | wall 7.3 → 5.5 s; interpretation 2.1 → 0.6 s | yes |

Nothing was reverted. The instance cache is the one change whose benefit is CPU only: it removes
about 3.7 s of typeclass work per compile of TFShiftDeriv, but the file's wall time is set by
proofs that elaborate in parallel, and its Lake time did not move (16 → 15 s). It can be
reverted without loss of build speed if fewer global instances are preferred.

## 9. Findings for a next pass, ranked

1. **Typeclass inference is now the dominant phase in every profiled HRTLean file** (2.5–9.8 s),
   mostly diffuse. The next named class is `Module.Free ℂ ↥V` (0.2 s per search, 4 searches in
   Thm35). Lever: head-class cache; expected gain under 1 s per file.
2. **Remaining `nlinarith` calls:** 53 in `HRTLean/`, each under 0.55 s in the traces (largest:
   Prop46, 0.53 s and three of 0.3 s). Expected gain about 1 s per file at most.
3. **Import overhead of the frozen layout** (60 files, about 150 s, 29% of HRTLean logged CPU)
   is the largest single item but is structural: frozen headers cannot change.
4. **Vendored `NoetherianFactor`** (tactic execution 15.6 s) is the slowest file in the build;
   it stays as upstream.

## 10. What is not established

- Whole-build wall and CPU: the after median is 6.5 s (3%) and 17 s logged CPU lower, but
  unchanged files varied more than that between runs. No whole-build speed-up is claimed.
- Single-file Lake times move by up to ±2 s on unchanged files; Δ values under 2 s in section 5
  are noise unless the file was edited.
- Section 7 is one run per file per side; the A/B numbers in section 8 (3 runs or interleaved
  pairs) are the stronger evidence.
- Phase totals are summed over threads; the TFShiftDeriv cache shows a phase can shrink without
  the wall time moving.
- Files outside the top 12 were not profiled.

## 11. Methodology and checks

As in test #1, section 10, with one addition: before/after clean rebuilds alternated via
`git checkout --detach <commit>` in one sequence. A/B on single files: warm serial
`lake env lean --profile <file>`, median of 3 runs; for the instance cache, 4 interleaved A/B
pairs.

Seal checks on `d7cd059`: build 0 errors; frozen-anchor guard OK; module check PASS; duplicate
names PASSED; graph gate exit 0; `git diff 551cf7f d7cd059 -- HRTLean/Frozen manifest` empty;
ABI 60/60; `check_trust_base.py`: token scan OK (157 files), closure walk OK (61 roots, standard
axioms only, 279 supplying modules, the same count as before the cleanup), leanchecker replay
279/279 modules pass: TRUST-BASE CHECK OK.

## 12. Pointers

- `ELABORATION_REPORT_2026-12-20-before.md`: test #1, the baseline for this comparison.
- `docs/audits/2026-12-20-dead-code-sweep.md`: the dead code sweep before both tests.
