# Seal audit: the 21 anchors of the update of 23 December 2026

- Date: 2026-12-23. Auditor: an independent reviewer (Claude Sonnet 5.6) with a refute-first brief,
  who wrote none of the audited code, statements or records. It audited the working tree that became
  the freeze commit, against the approved files at commit 0f1ccd1.
- Verdict: **PASS_WITH_NOTES** (no BLOCKER, no HIGH). Every one of the 4 definitions and 17 theorems
  passes on text, path, export, kind, state, hashes, implementation and source page.

## Report (condensed)

| Item | Verdict |
|---|---|
| Text identical to the approved files up to imports, one comment sentence and markers | PASS, 21 of 21 |
| Manifest: old 60 entries unchanged, all hashes recomputed, guard OK | PASS_WITH_NOTES (L1) |
| Axioms `propext`, `Classical.choice`, `Quot.sound` only; types equal to the provider's | PASS, 17 of 17 |
| Leftover references to the old folder | PASS |
| Approval record, ledger, STATUS, README | PASS_WITH_NOTES (L2, L3) |
| Statement fidelity, six statements checked again | PASS_WITH_NOTES (only the differences disclosed in D-27 to D-33) |

Conditional results, as disclosed: `iSup_countingFn_three` gives sup = 4 only as an equivalence;
`essExceptionalSet_twelvePoint` and `exceptionalSet_fourPoint` assume the relation of the cited
papers. The reviewer could not check seven of the eleven points of I against [13] (the four hull
vertices agree with the draft).

## Findings and resolutions

- L1 (LOW): 19 of the new `definition_closure` lists left out `Defs/Character.lean`, which is reached
  through `HRTLean/Infra/Character.lean`. Resolved: the new lists now follow imports through `Infra`.
  27 of the 60 older entries have the same omission; they are not edited, and `character_v1` is
  hashed as an anchor of its own, so a change to that file is caught.
- L2 (LOW): STATUS cited this file before it existed. Resolved.
- L3 (LOW) and two INFO notes on the README (source of the 21 statements, pages instead of lines, scope
  of the graph). Resolved.
- INFO: the approval record said that the scope note S-5 was approved on the card. Reworded.
- INFO: the points of I come from arXiv 2608.05044, Eq. (8.2) (reading R35, D-32).

## Checks by the orchestrator at the freeze

- Full `lake build`: success (20172 jobs).
- `compute_abi.py` before and after the move: the 21 hashes are identical.
- Frozen-anchor guard, module check, duplicate-name check and graph gate: pass.
- `check_trust_base.py`: 82 roots, 310 supplying modules outside core and Mathlib, standard axioms
  only. Kernel replay (`lake env leanchecker`): the 31 new modules on 2026-12-23, all with exit code 0;
  the other 279 passed on 2026-12-20 and neither they nor the toolchain pins changed since.
