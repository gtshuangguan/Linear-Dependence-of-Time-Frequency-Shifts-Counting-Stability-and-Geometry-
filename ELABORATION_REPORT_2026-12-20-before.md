# Elaboration report, 2026-12-20, before the cleanup pass

Elaboration test #1 of the code cleanup (lean-elaboration-test skill). It measures commit
`ce45593`, the state after the dead code sweep (`docs/audits/2026-12-20-dead-code-sweep.md`)
and before any performance change. The after-cleanup test is
`ELABORATION_REPORT_2026-12-20-after.md`. This report is measurement only; no fix was applied
in this pass.

## 1. Setup and provenance

| Item | Value |
|---|---|
| Commit measured | `ce45593` (clean tree; `git status --short` empty) |
| Extra reference run | `551cf7f`, the commit before the dead code sweep (one run, run 0) |
| Runs | 5 clean rebuilds of `ce45593`: runs 1a–1c 18:57–19:09 UTC back to back; runs 1d, 1e 19:34–19:44 UTC, alternated with the after-cleanup runs |
| Host | cloud container, 4 vCPU Intel Xeon @ 2.10 GHz, 15 GB RAM, Ubuntu 24.04, kernel 6.18 |
| Toolchain | Lean 4.37.1, Mathlib v4.37.1, TauCeti v4.37.0 |
| Timing tool | GNU `/usr/bin/time -v` (apt package `time`); per-file times from Lake's `Built … (Ns)` lines |
| Build target | `lake build` (default target `HRTLean`; it pulls in the 41 vendored `PaperLib` modules) |
| Co-running load | none: no other `lake` or `lean` process during any run |
| Upstream oleans | mathlib 8805, TauCeti 672, batteries 204, aesop 132 (all present; no upstream module was compiled in any run) |

## 2. Size snapshot

From `git ls-tree` at `ce45593` with the skill's `count_lean_lines.py` (comment-only files
excluded: none).

| Scope | Files | Lines | Non-comment lines |
|---|---|---|---|
| Whole tree | 159 | 45,248 | 35,687 |
| `HRTLean/` (with the facade) | 117 | 14,323 | 10,801 |
| `HRTLean/Frozen` (with `Defs`) | 60 | 2,395 | 1,094 |
| `HRTLean/Infra` | 21 | 5,750 | 4,714 |
| `HRTLean/Provider` | 35 | 6,060 | 4,876 |
| `vendor/PaperLib` | 41 | 30,823 | 24,816 |
| `scripts/TrustBase.lean` (not built) | 1 | 102 | 70 |

Non-module files: 0. The default target builds 158 modules (all of `HRTLean/` and all of
`vendor/PaperLib`), 45,146 lines; only `scripts/TrustBase.lean` is outside it.

## 3. Headline

| | Run 0, `551cf7f` (1 run) | Before cleanup, `ce45593` (5 runs) |
|---|---|---|
| Wall clock, median (range) | 3:02.9 | 3:18.6 (3:13.2–3:45.6) |
| User CPU, median (range) | 595 s | 652 s (625–762) |
| System CPU, median | 59 s | 66 s |
| %CPU | 357% | 357–371% |
| Logged CPU (sum of `Built` times), median (range) | 626 s | 679 s (658–812) |
| Implied parallelism | 3.42 | 3.46 |
| Peak RSS | 2.75 GB | 2.75 GB |
| Jobs / own modules compiled | 20,110 / 158 | 20,110 / 158 |
| Logged CPU per line | 13.9 ms | 15.0 ms |

**Host noise is large.** The 41 vendored PaperLib modules did not change between run 0 and
runs 1a–1e, yet their logged CPU ranged from 158 s to 218 s (+38%). Run 1a was slower across
every group. So the difference between run 0 and the later runs is host drift, not the sweep
(the sweep changed 33 lines). Section 9 has the consequences.

## 4. Build health

- Exit status 0 in every run; 0 errors; 0 `sorry`.
- Warnings: 21, all in `vendor/PaperLib` (20 deprecated names, 1 unused simp argument), left
  as vendored. `HRTLean/` has no warning. Run 0 had 32: the 11 extra were in `HRTLean/` and
  the dead code sweep removed them.
- No upstream compilation in any run (every `Built` line is an `HRTLean` or `PaperLib` module).
- No `maxHeartbeats` override, no `native_decide`, largest file 1,491 lines (limit 10,000).

## 5. Heavy tail

Files at or over 10 s / 20 s / 30 s / 40 s (median over runs): **10 / 2 / 0 / 0**. Every logged
job took at least 1.0 s, so all 158 modules are timing-visible.

| # | Module | Lines | Median (s) | Runs (s) |
|---|---|---|---|---|
| 1 | HRTLean.Infra.GaussProp55 | 646 | 22.0 | 25, 22, 23, 21, 19 |
| 2 | PaperLib…NoetherianFactor | 1,054 | 21.0 | 26, 23, 18, 21, 19 |
| 3 | HRTLean.Provider.Thm51Loj | 683 | 21.0 | 21, 19, 26, 24, 20 |
| 4 | HRTLean.Infra.TFShiftDeriv | 464 | 16.0 | 18, 14, 16, 16, 13 |
| 5 | HRTLean.Provider.Prop48 | 578 | 15.0 | 18, 17, 15, 14, 15 |
| 6 | HRTLean.Provider.Thm35 | 281 | 14.0 | 19, 14, 14, 14, 15 |
| 7 | PaperLib…UniformWeierstrass | 984 | 12.0 | 14, 15, 12, 12, 11 |
| 8 | HRTLean.Infra.Ellipsoid | 471 | 11.0 | 15, 11, 11, 12, 11 |
| 9 | PaperLib…StrongOMinimality | 1,491 | 10.0 | |
| 10 | HRTLean.Provider.Prop52RateLoj | 289 | 10.0 | |
| 11 | HRTLean.Provider.Prop46 | 536 | 9.7 | |
| 12 | HRTLean.Infra.StftDecay | 251 | 9.6 | |
| 13 | HRTLean.Infra.Gabor | 203 | 9.6 | |
| 14 | HRTLean.Provider.Prop52Sharp | 369 | 9.1 | |
| 15 | HRTLean.Provider.Prop53 | 163 | 9.1 | |

The full top 30 with after-cleanup values is in the after report.

## 6. Logged CPU by group (median of 5 runs)

| Group | Files | Lines | Logged CPU (s) | Per file (s) |
|---|---|---|---|---|
| HRTLean.Provider | 35 | 6,060 | 205.9 | 5.9 |
| HRTLean.Infra | 21 | 5,750 | 147.8 | 7.0 |
| PaperLib.Analysis | 20 | 17,747 | 115.0 | 5.8 |
| HRTLean.Frozen | 35 | 1,565 | 89.2 | 2.5 |
| PaperLib.ModelTheory | 21 | 13,076 | 60.7 | 2.9 |
| HRTLean.Frozen.Defs | 25 | 830 | 59.1 | 2.4 |
| HRTLean (facade) | 1 | 118 | 1.7 | 1.7 |

The 60 frozen files hold 2,395 lines but cost 148 s, 29% of the HRTLean logged CPU: each one
imports all of Mathlib and does almost nothing else.

## 7. Own-file profiles (warm, serial, after run 1c)

`lake env lean --profile <file>`, one file at a time. Phase times are summed over Lean's
elaboration threads, so they can exceed the wall time.

| File | Wall (s) | Typeclass | Tactic interpretation | Tactic execution | Kernel check | simp | Import | Dominant |
|---|---|---|---|---|---|---|---|---|
| Thm51Loj | 18.4 | 7.9 | 7.8 | 4.1 | 1.8 | 0.6 | 1.5 | typeclass ≈ interpretation |
| GaussProp55 | 12.9 | 8.8 | 7.6 | 4.0 | 1.6 | 0.8 | 1.2 | typeclass ≈ interpretation |
| Prop48 | 10.4 | 5.8 | 3.7 | 2.0 | 1.0 | 0.4 | 1.2 | typeclass |
| Thm35 | 9.8 | 5.3 | 2.9 | 1.2 | 0.9 | 0.7 | 1.3 | typeclass |
| TFShiftDeriv | 9.6 | 11.9 | 1.1 | 2.4 | 1.6 | 0.3 | 1.5 | typeclass |
| Ellipsoid | 6.3 | 2.7 | 3.2 | 1.0 | 0.5 | 0.6 | 1.2 | interpretation |
| Gabor | 6.3 | 3.4 | 1.4 | 0.8 | 0.6 | 0.3 | 1.4 | typeclass |
| Prop52RateLoj | 6.2 | 3.5 | 0.8 | 1.3 | 1.1 | 0.4 | 1.1 | typeclass |
| Prop46 | 6.0 | 4.2 | 2.0 | 1.6 | 0.6 | 0.4 | 1.1 | typeclass |
| StftDecay | 5.2 | 2.5 | 0.6 | 0.7 | 0.5 | 0.6 | 1.1 | typeclass |
| PaperLib NoetherianFactor | 14.3 | 2.6 | 3.5 | 16.7 | 0.5 | 1.1 | 0.5 | tactic execution |
| PaperLib UniformWeierstrass | 8.7 | 3.1 | 2.9 | 3.7 | 0.7 | 1.2 | 0.6 | tactic execution |

Attribution (`-Dtrace.profiler=true`, threshold 250 ms):

- **"Interpretation" is `nlinarith`.** Every large interpretation event in these files is
  Mathlib's `nlinarith` front end. Single calls: 4.4 s (`Thm51Loj`, the `{x | Φ x ≤ K ε²}`
  inclusion), 2.8 s (`Prop48`, `T = 0`), 2.5 s (`Thm35`, `1 < m * m`), 2.3 s, 1.8 s, 1.7 s and
  1.1 s (`GaussProp55.norm_rem_sq_le`), 1.0 s (`Gabor`), 0.4–0.65 s each (five in `Ellipsoid`).
  Most of these goals are linear once one product is supplied, or follow from one lemma.
- **Typeclass time is mostly diffuse,** except one named class: `ContinuousSMul`.
  `ContinuousSMul ℝ (Rd d)` takes about 0.9 s per search (0.3 s of it a failing
  `ProperSMul.toContinuousSMul` unification), `ContinuousSMul ℝ (L2 d)` about 0.5 s and
  `ContinuousSMul ℂ (L2 d)` about 0.4 s. `TFShiftDeriv` runs 8 such searches.
- **Import** costs 1.1–1.5 s in every HRTLean file (each imports all of Mathlib).

## 8. Findings, ranked by actionability (measurement only; nothing applied in this pass)

1. **Slow `nlinarith` calls** in Thm51Loj, GaussProp55, Prop48, Thm35, Ellipsoid, Gabor.
   Lever: nlinarith/linarith elimination. Expected: 1–6 s per file, 15–40% of those files.
2. **`ContinuousSMul` searches** in TFShiftDeriv (8 searches, about 5 s of typeclass CPU).
   Lever: a top-level instance cache for `Rd d` and `L2 d`. Expected: typeclass CPU down
   several seconds; wall effect uncertain, because the affected proofs elaborate in parallel.
3. **Import overhead of the frozen layout:** 60 frozen files × about 2.5 s = 148 s, 29% of
   HRTLean logged CPU. Lever: import narrowing. Not applicable: the frozen files' headers are
   frozen, and narrowing the 56 Infra/Provider files saves at most about 0.5 s each with a high
   false-positive rate. Not pursued.
4. **Vendored `NoetherianFactor`** (14 s warm, tactic-execution bound) and `UniformWeierstrass`.
   Not pursued: vendored code stays as upstream (see the dead code sweep record).
5. **Diffuse typeclass time** (4–9 s per heavy file, thousands of sub-100 ms searches).
   No single lever; no fix promised.

## 9. What is not established

- **Whole-build wall and CPU are noise-bound on this host.** Unchanged code varied by up to 38%
  between runs. A whole-build difference under about 10% between two commits is not evidence of
  a change unless the runs alternate and an unchanged control group moves less.
- Lake's per-file `Built` times are wall times of each Lean process under 4-way contention; they
  run 25–60% above the warm serial times in section 7.
- Profiles in section 7 are single runs; repeated serial runs of one file vary by about 10%.
- Phase totals are summed over threads; a phase can shrink without the file's wall time moving.
- Files outside the top 12 were not profiled.

## 10. Methodology (verbatim)

```bash
# size (at the measured commit)
python3 count_lean_lines.py HEAD [prefix]
# clean, project-only rebuild (only this repository's own build outputs are removed)
B=.lake/build
rm -rf $B/lib/lean/HRTLean $B/lib/lean/PaperLib $B/ir/HRTLean $B/ir/PaperLib
rm -f  $B/lib/lean/HRTLean.* $B/ir/HRTLean.*
/usr/bin/time -v lake build > build.log 2>&1
# per-file times
grep -oE "Built (HRTLean|PaperLib)\.[^ ]+ \(([0-9.]+)m?s\)" build.log
# warm serial profiles, one file at a time
lake env lean --profile HRTLean/<Dir>/<File>.lean 2>&1 | tail -30
# attribution
lake env lean -Dtrace.profiler=true -Dtrace.profiler.threshold=250 HRTLean/<Dir>/<File>.lean
```

Never `lake clean`, never `lake update`; no dependency artifact was touched.

## 11. Pointers

- `ELABORATION_REPORT_2026-12-20-after.md`: elaboration test #2, after the cleanup pass, with the
  before/after comparison.
- `docs/audits/2026-12-20-dead-code-sweep.md`: the dead code sweep that preceded this test.
- No earlier elaboration report exists for this repository; this is the first baseline.
