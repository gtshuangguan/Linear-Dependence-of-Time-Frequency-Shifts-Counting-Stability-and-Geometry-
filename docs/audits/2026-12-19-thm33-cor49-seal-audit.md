# Seal audit: Theorem 3.3 and Corollary 4.9 (both parts)

- Manifest ids:
  - `posSemidef_projGram_sub_gramBeta_v1` (`HRT.posSemidef_projGram_sub_gramBeta`, `HRTLean/Frozen/Thm33.lean`)
  - `sum_infDist_sq_ge_gramBeta_v1` (`HRT.sum_infDist_sq_ge_gramBeta`, `HRTLean/Frozen/Cor49Ineq.lean`)
  - `card_le_of_separated_subset_effExceptionalSet_v1`
    (`HRT.card_le_of_separated_subset_effExceptionalSet`, `HRTLean/Frozen/Cor49Card.lean`)
- Seal commit: 7882950 (parent 83c266a, which added `Infra/ExpSum.lean`; Cor 4.9 helpers came in
  aea05fa).
- Auditor: independent reviewer agent with a refute-first brief. It worked in a separate worktree
  (`/tmp/audit33/wt` at 7882950) that shared only `.lake/packages`, and changed no file in
  `/home/user/HRTLean`. The repository's `git status` was clean afterwards, and so were all nine
  package checkouts. Scratch files are under `/tmp/audit33/`: `scratch/axioms.lean`,
  `scratch/probe33.lean`, `scratch/neg33.lean`, `scratch/refs.lean`, `tools/hashes.py`,
  `negtree/`.
- Date: 2026-12-19.

## Verdict: **PASS**

There are no BLOCKER, HIGH or MEDIUM findings. All of the following check out:
- seal mechanics, hashes, ABI (36/36), build and guards;
- axioms (standard three only) and kernel replay of the full 35-module project closure;
- statement fidelity, including an independent reconstruction from the paper and non-vacuity;
- the mathematics of route PR-14.

The findings are process and documentation items (LOW) and INFO notes.

## Findings

1. **LOW (process): the route rulings for PR-13 and PR-14 are pending, but the seals they support
   are credited PROVED.**
   - `docs/DEVIATIONS.md:49-50` have Status "ROUTE (statement unchanged), ruling pending".
   - `README.md:47` says "rulings on PR-12 to PR-14 are pending".
   - The orchestrator reference (`references/errata-and-deviations.md`, "The author rules on …
     every change of proof route that replaces a printed argument or an external theorem").
     PR-14 replaces both the Hilbert–Schmidt argument and the use of the external (eq:fwp)/Moyal
     citation.
   - This does not affect the frozen statements: they are byte-identical to the approved draft
     and kernel-checked.
   - Three route rows are now open (PR-12, PR-13, PR-14). The pending ruling request should cover
     all three.
2. **LOW (documentation): the PR-14 cost cell does not say what drops out of the Lean
   development.** (`docs/DEVIATIONS.md:50`, "Reason and cost".)
   - What drops out:
     - (eq:fwp), the Fourier–Wigner/Hilbert–Schmidt Plancherel identity at L316–L319, is not
       formalized. The graph marks node `eq:fwp` REPLACED_BY_ROUTE, `graph/DEPGRAPH.md:628-630`.
     - The claims that φ ∈ C^{N−1} and that its derivatives vanish on ∂Q (part of the
       `#intphi` SOURCE_CONCLUSION, `graph/DEPGRAPH.md:835`) are not proved.
   - The row does say "`C^{N−1}` smoothness of `φ` is not used", but neither item appears in the
     Scope table (S-2, `docs/DEVIATIONS.md:57`). After the Prop 4.8 audit, Lemma 4.5 was handled
     there explicitly; these items should be too.
   - PR-11 and PR-12 each have an explicit "Cost:" sentence. PR-14 has none.
3. **INFO: stale graph NOTE fields** (the linter does not read them):
   - `graph/DEPGRAPH.md:604` (`ext:moyal`): "Must be proved in Lean (EXTERNAL_POLICY); Mathlib has
     no STFT, so this needs Plancherel on L^2(R^d)." It still reads as an open obligation,
     although LEAN_STATUS (l.601) is PROVED_HELPER.
   - `graph/DEPGRAPH.md:631` (`eq:fwp`): "Only finite-rank X … is consumed
     (thm:gram-projections#cAc)". After the re-split, `eq:fwp` is consumed only by the source
     route `thm:gram-projections#hs` (l.783), which is NOT_STARTED and not credited.
4. **INFO: docstring wording.**
   - `HRTLean/Infra/Moyal.lean:22-23` says Moyal is proved "by Tonelli/Fubini in `(x, t)` and
     Parseval in `t` for a.e. `x`". Parseval converts the ξ-integral into a t-integral
     (`integral_conj_V_mul_V`, l.232-237), so "Parseval in ξ" is the accurate wording.
   - The mathematics is right.
5. **INFO: `‖f‖ = 1` and `κ < 1` are unused in the Thm 3.3 proof, and this is harmless.** It is
   disclosed in `HRTLean/Provider/Thm33.lean:31`, in the binders `_hf`/`_hκ1` (l.114-115), in
   PR-14 and in the graph LEAN_NOTE.
   - Both are SOURCE premises (l.396-397), and the frozen statement keeps them.
   - The proved statement is more general, not different. A and κ² both scale as ‖f‖⁴, so the
     normalization does not matter.
   - When ‖f‖ = 1 and r > 0, κ < 1 already follows from (eq:radius) and Lemma 2.1(2).
   - The hypotheses are jointly satisfiable (Evidence 7, P2). This is therefore not a symptom of a
     mis-stated or vacuous theorem.
   - Cor 4.9(1) does use `hf` (`Provider/Cor49Ineq.lean:246`, unit vectors).
6. **INFO (pre-existing, outside the seal diff):** `Frozen/Defs/Character.lean` (and the Infra
   statement `memLp_character_mul` that `Defs/Modulation.lean` uses) is still missing from the
   definition closures of all three anchors. This is the same issue as the Prop 4.6 audit
   finding 5 and the Prop 4.8 audit finding 6. It is still open, and neither file has changed.
7. **INFO: graph convention.**
   - `thm:gram-projections#moyal` depends on `sec2.1#weyl`, which is PARTIAL. The part it uses is
     proved: `HRT.tfShift_comm`, used by `stft_eq_conj_mul_stft`,
     `HRTLean/Infra/StftDecay.lean:108-114`. This is the same convention the Prop 4.6 and
     Prop 4.8 audits accepted.
   - `#psinorm` is PROVED_HELPER, while `#dual` is PROVED_HELPER_BY_ROUTE, although both concern
     the route-defined ψ_i. This is defensible: Lean's `psibar` equals conj ψ_i on the interior of
     Q, because the source's differential operator acts on each exponential by the multiplier
     `m_i(ξ_q)`.
8. **INFO (tooling):**
   - `lake env leanchecker <Module>` without `--fresh` replays only the declarations of the named
     module. The three commands in the brief therefore replay only the three one-line seals. I
     replayed every one of the 35 project modules in the closure (Evidence 6).
   - `leanchecker --help` is not a help flag: it is taken as an unknown flag and checks the
     current project. It was OOM-killed here (rc 137) and wrote nothing.
   - In this module system, `ConstantInfo.value?` printed `none` for imported theorems, but
     matching on `.thmInfo` shows the values are present. The constant walk uses `.thmInfo`.

## Evidence checked

### 1. Seal diff, hashes and manifest
- `git diff --stat 83c266a 7882950` touches 14 files:
  - `HRTLean.lean` (+8 imports);
  - the three frozen files (1 line each);
  - `Infra/ExpSum.lean` (docstring only, +1 line);
  - `Infra/GramBeta.lean` (new);
  - `Infra/Moyal.lean` (new, 407 lines);
  - the three providers;
  - `README.md`, `docs/DEVIATIONS.md` (+PR-14), `graph/DEPGRAPH.md`, `manifest/frozen-anchors.json`
    (3 lines).

  Between 3760d20 and 7882950, nothing changed in `HRTLean/Frozen/` beyond the three proof
  bodies. `scripts/`, `lakefile*`, `lake-manifest.json`, `lean-toolchain` and `source/` did not
  change.
- Proof bodies (`by sorry` → one line):
  - Thm33.lean:37 `by exact HRT.Provider.posSemidef_projGram_sub_gramBeta hd f hf hκ0 hκ1 hr hfr hN hδ Z hZ`.
    The explicit binders are `hd f hf hκ0 hκ1 hr hfr hN hδ Z hZ`, in order.
  - Cor49Ineq.lean:81 `… hd f hf hκ0 hκ1 hr hfr hN hδ Z hZ V hV hmN`. This is in order; the
    instance binder and `{m}` are implicit.
  - Cor49Card.lean:126 `… hd hm hκ0 hκ1 hr hδ`. This is in order.
- Manifest diff: only the three `"state": "DRAFT_SORRY"` → `"SEALED"` lines changed.
  `implementation` names the provider exports, and `draft_allowlist` is empty.
- Hashes were recomputed independently from git blobs (`/tmp/audit33/tools/hashes.py`, same split
  as the guard), for all 36 anchors:
  - 83c266a: 36 ok / 0 bad (32 SEALED, 4 DRAFT).
  - 7882950: 36 ok / 0 bad (35 SEALED, 1 DRAFT, namely Thm410).
  - Prefixes: Thm33 `7f15e967…`, Cor49Ineq `42f909ad…`, Cor49Card `305271ec…`. The suffix is
    `0c7ddba2…` for all three. Every definition-closure file matches.
  - `git log -S` shows that the three prefix hashes and the three ABI hashes were introduced at
    the freeze commit 14bfec3 and never changed. The frozen files were touched only at 14bfec3
    and 7882950.
- Manifest sha256 at 7882950 is `88ecf2ba…0094`, which equals the `FROZEN_MANIFEST` pin in
  `graph/DEPGRAPH.md:10`. The parent value was `0cabc954…a55a`.
- The statement text and the docstrings of all three theorems are character-identical to the
  approved draft (`docs/approvals/2026-12-19-Phase2Draft.lean.txt`). `gramBeta` is identical to
  the draft body.
- Quarantine:
  - The only remaining DRAFT is Thm410. `Provider/Thm410` is imported only by `Frozen/Thm410`,
    and nothing imports `Frozen/Thm410`. Those two modules are the only ones that the root
    `HRTLean.lean` does not import.
  - The root imports `Frozen.{Thm33,Cor49Ineq,Cor49Card}`, `Infra.{GramBeta,Moyal}` and the three
    providers.
  - The 35-module project closure of the sealed modules contains no Thm410 module.
- Static scan of `HRTLean/` for sorry, admit, axiom, native_decide, implemented_by, extern,
  set_option, unsafe, partial, opaque, run_cmd, initialize, elab and macro: the only hit is
  `Frozen/Thm410.lean:37 by sorry`.
- The new Infra and Provider files declare no `instance`, `attribute`, `notation`, `@[simp]` or
  scoped or local option. A private import therefore cannot change how the frozen statement
  elaborates, and the ABI match confirms it.

### 2. Guards (in the worktree)

| Command | Result | rc |
|---|---|---|
| `check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json` | `FROZEN-ANCHOR GUARD OK` | 0 |
| `check_lean_modules.py` | `PASS (65 Lean files, 0 comparator configurations)` | 0 |
| `check_duplicate_names.py --root .` | `PASSED (65 files)` | 0 |
| `proof_depgraph.py --db graph/DEPGRAPH.md --source-root . --check --require-all-reachable` | silent | 0 |

Negative controls, run on a `git archive` copy (`/tmp/audit33/negtree`):

| Mutation | Result |
|---|---|
| Thm33 seal body missing `hZ` | GUARD FAILED, rc=1 |
| restored | rc=0 |
| Cor49Ineq body `by simpa using …` | GUARD FAILED |
| extra binder in the Cor49Card prefix | prefix hash drift + body mismatch, FAILED |
| `import HRTLean.Provider.Thm410` added to `Infra/GramBeta` | "DRAFT provider imported … outside its provider", FAILED for the three frozen files |
| graph with the parent's manifest pin | linter rc=1 |

### 3. Build
- `lake build` exited with rc=0: `Build completed successfully (18577 jobs)`, 1m22s. All 65 project
  modules (`Built HRTLean…` ×65) were compiled from source in the fresh worktree.
- There was exactly one warning: `HRTLean/Frozen/Thm410.lean:28:8: declaration uses 'sorry'`.
  The three sealed files, the providers and the new Infra files produced no warnings.

### 4. ABI
- `python3 scripts/compute_abi.py manifest/frozen-anchors.json > /tmp/audit33/abi.txt` took 3m07s,
  rc=0, and printed 36 lines. **36/36** match the manifest `abi_sha256` by export name:
  - `HRT.posSemidef_projGram_sub_gramBeta` `d5dc1387…4a97`
  - `HRT.sum_infDist_sq_ge_gramBeta` `857e969f…1c8c`
  - `HRT.card_le_of_separated_subset_effExceptionalSet` `c392462a…e8a`

### 5. Axioms (`/tmp/audit33/scratch/axioms.lean`)
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for:
  - the three frozen exports;
  - `HRT.Provider.posSemidef_projGram_sub_gramBeta`;
  - `HRT.Moyal.integral_conj_V_mul_V`;
  - `HRT.Moyal.fourier_toLp_ae`.
- Independent iterative constant walk over types, values (`.thmInfo`, `.defnInfo`, `.opaqueInfo`),
  constructors, recursor rules and inductive families. It flags unsafe and partial constants and
  missing constants.

| root | closure | HRT consts | axioms | flags |
|---|---|---|---|---|
| `HRT.posSemidef_projGram_sub_gramBeta` | 57605 | 179 | propext, Quot.sound, Classical.choice | none |
| `HRT.sum_infDist_sq_ge_gramBeta` | 60607 | 203 | same | none |
| `HRT.card_le_of_separated_subset_effExceptionalSet` | 60637 | 215 | same | none |
| control: DRAFT `HRT.effExceptionalSet_cover_volume` | 34483 | 46 | + `sorryAx` ✓ | none |

### 6. Kernel replay
- The project import closure of the three sealed modules has 35 modules:
  - 19 Frozen modules: 14 Defs (Character, EffExceptionalSet, ExceptionalSet, GaborSpan,
    GramBeta, GramEig, L2, Modulation, Phase, Rd, SigmaSep, Stft, TfShift, Translation) and 5
    anchors (GramEigSpec, Lemma22, Thm33, Cor49Ineq, Cor49Card);
  - 8 Infra: Character, ExpSum, Gabor, GramBeta, Moyal, Packing, StftDecay, TFShift;
  - 8 Provider: Cor49Card, Cor49Ineq, GramEigSpec, Lemma22, Prop46, TfShiftApplyAe, Thm33, Thm47.
- `lake env leanchecker <Module>` (never `--fresh`):
  - The three commands from the brief: `HRTLean.Frozen.Thm33` rc=0 (4s),
    `HRTLean.Frozen.Cor49Ineq` rc=0 (5s), `HRTLean.Frozen.Cor49Card` rc=0 (4s).
  - Over the whole closure: **rc=0 on 35/35** (195s, run sequentially).
  - Control: a nonexistent module gives rc=1 ("Could not find any oleans").

### 7. Statement fidelity (Thm 3.3 L395–L411 with (eq:beta); Cor 4.9 L1106–L1116; rulings R2, R9, R10, R11, R12)

Source reconstruction, made independently from the raw TeX (`source/arxiv_version.tex`, sha256
`365cb4a3…dc18`, matching the manifest revision):

- **Thm 3.3.**
  - Premises: f ∈ L², ‖f‖ = 1, 0 < κ < 1, r > 0 with |V_ff(w)| ≥ κ for |w| ≤ r (closed ball,
    l.245), N ≥ 2, δ > 0.
  - Quantifiers: ∃β(d,N,r,κ,δ) > 0, then ∀ δ-separated Z.
  - Conclusion: A = (|⟨π(z_i)f, π(z_j)f⟩|²) ≥ βI.
  - R10 freezes the explicit β of (eq:beta) together with β > 0. The arithmetic of L494–L499
    gives exactly this β: |c_i|²(∫φ)²/‖ψ_i‖² ≥ (‖c‖²/N)(2s)^{4d}(N+1)^{−4d}/((2s)^{2d}(1+…)^{2(N−1)}),
    with s = r/√(2d).
- **Cor 4.9(1).**
  - Same premises, plus V of dimension ≤ m with m² < N.
  - Conclusion: Σ dist(π(z_i)f, V)² ≥ (N − m²)β/2.
- **Cor 4.9(2).**
  - N = m² + 1, so N ≥ 2 ⇔ m ≥ 1.
  - ∃ε = ε(d,N,r,κ,δ) > 0, chosen before f and V (R11). Every δ-separated subset of
    {z : dist(π(z)f,V) ≤ ε} has at most m² points.

Five-bin binder tables (expanded through `stft`, `tfShift`, `gramBeta`, `effExceptionalSet`,
`L2`, `Phase`):

| Thm 3.3 binder | bin | source/ruling |
|---|---|---|
| `{d : ℕ}` | TYPING | ℝ^d |
| `hd : 1 ≤ d` | RULED | R2 / D-2 |
| `f : L2 d` | SOURCE | l.396 |
| `hf : ‖f‖ = 1` | SOURCE | l.396 |
| `{κ r : ℝ}` | SOURCE | l.396 |
| `hκ0 : 0 < κ` | SOURCE | l.396 |
| `hκ1 : κ < 1` | SOURCE | l.396 |
| `hr : 0 < r` | SOURCE | l.396 |
| `hfr : ∀ w, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖` | SOURCE | eq:radius l.397–399, closed ball l.245 |
| `{N : ℕ}` | SOURCE | l.401 |
| `hN : 2 ≤ N` | SOURCE | l.401 |
| `{δ : ℝ}` | SOURCE | l.401 |
| `hδ : 0 < δ` | SOURCE | l.401 |
| `Z : Fin N → Phase d` | SOURCE | l.401, encoding per R9 |
| `hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)` | SOURCE | l.244, R9 |

Counts: S 14, STANDING 0, T 1, R 1, **EXCESS 0**.

Cor 4.9(1) adds the following, for counts S 18, T 1, R 2, **EXCESS 0**:
- `V` (SOURCE, l.1112);
- `[FiniteDimensional ℂ V]` (RULED, R9);
- `{m}`, `hV : finrank ≤ m`, `hmN : m^2 < N` (SOURCE, l.1112).

Cor 4.9(2) binders, for counts S 17, T 1, R 2, **EXCESS 0**:
- TYPING: `{d}`.
- RULED: `hd` (R2) and `FiniteDimensional` (R9).
- SOURCE: `m`, `hm : 1 ≤ m` (N = m²+1 ≥ 2), κ, r, δ, `hκ0`, `hκ1`, `hr`, `hδ`, `f`, `hf`, `hfr`,
  `V`, `hV`, `S`, `S ⊆ E_ε`, `S` δ-separated.

All three tables agree with the Phase 2 statement audit (`docs/audits/2026-12-19-phase2-statement-audit.md:63,68,69`).

Definitions:
- **Literal definitions.**
  - `stft g f w = inner ℂ (tfShift w g) f`, which is ⟨f, π(w)g⟩ with the paper's convention (I-1).
  - `tfShift (a,b) = M_b ∘ T_a`, so π(a,b)f(t) = e^{2πib·t} f(t−a) (l.74). This is pinned by the
    sealed `tfShift_apply_ae`.
  - `gramBeta` is the literal (eq:beta): `zpow` with exponent −2(N−1) ∈ ℤ, and every cast sits on
    a leaf.
  - `effExceptionalSet f V ε = {z | infDist (π(z)f) V ≤ ε}` (l.816–818).
  - `L2 = Lp ℂ 2 volume` on `EuclideanSpace ℝ (Fin d)`.
  - `Phase = WithLp 2 (Rd × Rd)` (Euclidean, R1).
- **`PosSemidef`** (Mathlib `PosDef.lean:66`, under `ComplexOrder`) means Hermitian and
  `0 ≤ star x ⬝ᵥ M *ᵥ x` for all x. That is exactly A − βI ≥ 0.
- Verdict for each: BODY_MATCH OK; PUBLIC_CARRIER OK; WELL_DEFINEDNESS N/A_LITERAL; DEFINITION
  sound.

Probes (`/tmp/audit33/scratch/probe33.lean`): all compile, rc=0, and every probe theorem uses
only the standard three axioms.
- **P0.** `gramBeta 1 2 r κ δ = κ²/2 · (2r/(√2·9))² · ((1 + 2/(2rδ))²)⁻¹`, proved by `unfold;
  norm_num`. In general, `gramBeta d N r κ δ` equals the formula with
  `((1 + dN/(2rδ))^{2(N−1)})⁻¹`, a natural-number power.
- **P1, `paperThm33`.** I wrote the theorem from the paper without using the Lean definitions:
  - inputs: a `closedBall 0 r` hypothesis on `‖inner ℂ (π(w)f) f‖`, separation `δ ≤ ‖z_i − z_j‖`,
    and β written out from (eq:beta);
  - conclusion: `β Σ‖c_i‖² ≤ Re Σ_i (Ac)_i conj(c_i)` for every c, with the paper's ⟨Ac,c⟩.

  It follows from the frozen export. This also checks the argument order
  `gramBeta d N r κ δ`.
- **P2, `thm33_instance`: non-vacuity.** For d = 1:
  - f is a normalized `indicatorConstLp` of the unit ball, with ‖f‖ = 1.
  - r comes from the continuity of V_ff at 0 (`continuous_stft`, `stft_self_zero`).
  - The other parameters are κ = 1/2, N = 2, Z = {0, z₁} with z₁ ≠ 0 and δ = |z₁|.

  Every hypothesis of Thm 3.3 holds. The export then gives a nontrivial consequence:
  `|⟪f, π(z₁)f⟫|² ≤ 1 − β < 1`.
- **P3, `cor49ineq_instance`.** The Cor 4.9(1) hypotheses hold (m = 1, V = span{f}, N = 2), and
  the export applies.
- **P4/P4′, `cor49card_content`, `cor49card_concrete`.**
  - For m = 1 the export gives ε > 0 such that 0 ∈ E_ε(f, span f), and dist(π(z)f, span f) > ε
    for every |z| ≥ δ.
  - Combined with P2, there is a concrete f, r, ε for which this holds. The "in particular" has
    content.
- **P5.**
  - Paper form of Cor 4.9(1), with dist written as `⨅ v : V, ‖π(z_i)f − v‖`.
  - Paper form of Cor 4.9(2) for arbitrary, possibly infinite, sets `S : Set (Phase d)` with
    `S.encard ≤ m²` and E_ε written out.
  - Both follow from the exports. Using `Finset` loses nothing.

Controls (`/tmp/audit33/scratch/neg33.lean`, rc=0):
- The frozen type is `==` the provider type for all three (level params `[]`). The frozen value
  is `fun … => HRT.Provider.… hd f hf …`.
- Positive control: the exact frozen type, written in a file that imports only the frozen
  modules, is closed by the export.
- Mutations rejected by `fail_if_success`:
  - 2β instead of β (Thm 3.3);
  - an open-ball radius hypothesis;
  - Cor 4.9(1) without the factor 1/2;
  - Cor 4.9(2) bound `m² − 1`.
- Harness control: `fail_if_success fail_if_success exact` on the true type passes.

Hypotheses unused by the proof (`‖f‖ = 1`, `κ < 1`): see finding 5. They are harmless.

### 8. Mathematics of route PR-14 (read against `Infra/Moyal.lean`, `Provider/Thm33.lean`, `Infra/GramBeta.lean`, `Infra/ExpSum.lean`)

The kernel checks every step, so this review is about meaning and about whether intermediate
statements could hide junk values. None can: the frozen statements contain no integrals. Each
integral identity used is stated with proved integrability (`integrable_norm_V_sq`, `hint`,
`hint2`, `integrable_norm_V_sq_mul_norm_esum_sq`), and a junk 0 would make those identities false
and unprovable.

- **`fourier_toLp_ae` (l.47–86).**
  - Claim: on L¹ ∩ L², the L² Fourier transform equals 𝓕h a.e.
  - Proof:
    - Both sides are locally integrable.
    - Against every real C_c^∞ test function g, ∫ g·u = ⟨u, φ⟩ as tempered distributions, and
      `Lp.fourier_toTemperedDistribution_eq` with `fourier_apply` moves 𝓕 onto the Schwartz
      function φ.
    - Self-duality `integral_fourierIntegral_smul_eq_flip` (with `innerₗ` symmetric) gives
      ∫ φ·𝓕h.
    - `ae_eq_zero_of_integral_contDiff_smul_eq_zero` concludes.
  - Sound.
- **`integral_conj_fourier_mul` (Parseval on L¹ ∩ L²).** It comes from `Lp.inner_fourier_eq` and
  the a.e. agreement. The orientation ∫ conj(𝓕k)𝓕h = ∫ conj(k)h is Mathlib's: `inner` is
  conjugate-linear in the first slot.
- **`stft_toLp_eq_fourier`.**
  - V_g f(x,ξ) = ⟪π(x,ξ)g, f⟫ = ∫ conj(e^{2πiξ·t} g(t−x)) f(t) dt = ∫ e^{−2πiξ·t} conj(g(t−x)) f(t) dt.
    With Mathlib's 𝓕h(ξ) = ∫ e^{−2πi⟨t,ξ⟩}h(t)dt, this is 𝓕(win g f x)(ξ), where
    `win g f x t = conj(g(t−x)) f(t)`.
  - The paper's V_g f(x,ξ) = ⟨f, π(x,ξ)g⟩ = ∫ f conj(π g) gives the same function. The signs and
    conjugations match.
- **Moyal, `integral_conj_V_mul_V`.**
  - Statement: ∫ conj(V_{g₂}f₂) V_{g₁}f₁ = ⟪f₂,f₁⟫⟪g₁,g₂⟫ (Mathlib convention).
  - In the paper's convention this reads ∫ V_{g₁}f₁ conj(V_{g₂}f₂) = ⟨f₁,f₂⟩ conj⟨g₁,g₂⟩. That
    is Gröchenig 3.2.1 as quoted at l.313 and in the `ext:moyal` SOURCE_CONCLUSION.
  - Proof:
    - Fubini on ℝ^d × ℝ^d (`volume.prod volume`, integrability via |ab| ≤ |a|²+|b|²).
    - Parseval in ξ for a.e. x (the window is in L² for a.e. x, `ae_memLp_win`).
    - A Fubini swap, then translation invariance in x, which gives ∫ conj(g₁(u))g₂(u) du = ⟪g₁,g₂⟫.
  - Sound.
- **Key identity, `integral_norm_V_sq_mul_ech`.**
  - Covariance (`stft_eq_conj_mul_stft`, via `tfShift_comm`): V_f f(p) = conj(e^{2πiσ(p,z)})
    V_{π(z)f}π(z)f(p).
  - Hence conj(V_{πf}πf)·V_ff = |V_ff|²·e^{−2πiσ(p,z)} = |V_ff|²·e^{2πiσ(z,p)}.
  - `symp z w = a·b′ − b·a′` is the paper's ω(z,w) (l.271–273), and `symp_comm` gives
    σ(p,z) = −σ(z,p).
  - Moyal with f₁ = g₁ = f and f₂ = g₂ = π(z)f gives ⟪π(z)f,f⟫⟪f,π(z)f⟫ = |V_ff(z)|².
- **Quadratic form, `sum_conj_mul_norm_stft_sq`.**
  - Pointwise: |V|²|Σ c_j e_j|² = Σ_i conj(c_i) Σ_j |V|² e(σ(z_j − z_i,·)) c_j, using
    `ech_sub`: e(σ(z−z′)) = conj e(σ(z′)) e(σ(z)).
  - Each term is integrable (|ech| = 1). Integrating term by term gives
    Σ_{ij} conj(c_i) c_j |V_ff(z_j − z_i)|².
  - The provider (`hA`, l.124–126) sets A_ij = |V_ff(Z_j − Z_i)|² through
    `norm_inner_tfShift_tfShift_eq` (eq:modulus) and `norm_inner_symm`. Then
    `star x ⬝ᵥ A *ᵥ x` equals exactly that sum (e1, l.137–140).
  - The quantity Σ_i conj(x_i)(Ax)_i is the paper's ⟨Ax,x⟩.
- **Cube.** The cube is handled by the change of variables
  T = ofLp ∘ phaseEuclid ∘ toLp : ℝ^d × ℝ^d → (Fin (d+d) → ℝ).
  - T is measure-preserving from `volume.prod volume` to `volume`: it is a composition of
    `WithLp.volume_preserving_toLp`, `LinearIsometryEquiv.measurePreserving` and
    `PiLp.volume_preserving_ofLp`.
  - T is a measurable embedding, so `setIntegral_preimage_emb` applies.
  - ν_j = phaseEuclid(J z_j) is δ-separated (`dist_phaseJ`, an isometry), and
    ⟪ν_j, T p⟫ = ⟪J z_j, p⟫ = σ(z_j, p) (`inner_phaseJ`).
  - The preimage S of [−s,s]^{d+d} with s = r/√(d+d) lies in the closed ball of radius r:
    `norm_le_of_abs_le` gives ‖v‖ ≤ √n·s = r.
  - On S, κ² ≤ |V_ff|² by `hfr`, so the restriction is a lower bound by
    `integral_mono_of_nonneg` and `setIntegral_le_integral`, both with proved integrability.
- **`expSum_lower_bound`** has the constant
  (1/N)(2s/(N+1)²)^n (1 + √n N/(4sδ))^{−2(N−1)}.
  - With n = 2d and s = r/√(2d): √n N/(4sδ) = dN/(2rδ), and 2s/(N+1)² = 2r/(√(2d)(N+1)²).
  - `gramBeta_eq` (field_simp and `Real.sq_sqrt`, zpow → inverse of a natural power) proves that
    κ² times this constant is `gramBeta`.
  - The ExpSum test functions: `psibar` equals conj ψ_i on Q. The source's operator
    Π(I + D_{e_ij}/|ν_i−ν_j|) multiplies e^{2πiξ·w} by Π(1 + ⟨ν_i−ν_j,ξ⟩/|ν_i−ν_j|²), which is
    `mpoly`. ξ_q = (N−2q)/(4s) is the source's expansion of cos^N.
- **Cor 4.9.**
  - `sum_infDist_sq_ge_of_posSemidef`:
    - Coordinates of x⊗y* in an orthonormal basis of W = V + span{π(z_j)f} give
      ⟪w_i, w_j⟫ = |⟪u_i,u_j⟫|². So `gramEig w` is the spectrum of A.
    - λ_last ≥ β comes from the Riesz bound (`riesz_of_posSemidef`). Monotonicity
      (`gramEig_spec`) gives λ_i ≥ β for every i.
    - The sealed Lemma 2.2 (`gramEig_le_sum_infDist_sq`) is applied with
      F = span{b_s ⊗ b_t*}, which has dim F ≤ m².
    - `infDist_rankOneCoord_sq_le` shows dist(x⊗x*, F)² ≤ 1 − ‖v‖⁴ ≤ 2 dist(u,V)², with
      v = P_V u. This is the source computation at l.1121.
  - The export consumes the **sealed frozen** `HRT.posSemidef_projGram_sub_gramBeta`
    (`Provider/Cor49Ineq.lean:247`).
  - Cor 4.9(2):
    - ε = √(β/(4N)) with N = m²+1, from `gramBeta_pos`.
    - N points would give β/2 ≤ Nε² = β/4, a contradiction.
    - The export consumes the **sealed frozen** `HRT.sum_infDist_sq_ge_gramBeta`
      (`Provider/Cor49Card.lean:83`).
    - `card_le_of_separated_subset_aux` is a conditional helper under its own name. Its premise
      is discharged at its only use.

### 9. Documentation
- README:
  - l.36 and l.41 read "PROVED (sealed, independent seal audit pending)". This is accurate before
    this audit; update it to "audit PASS" once the audit is recorded.
  - l.47: "rulings on PR-12 to PR-14 are pending". Accurate.
- DEVIATIONS PR-14 (l.50):
  - The row has 5 cells, and its `|` characters inside code spans are escaped.
  - (a), (b) and (c) describe the code accurately: Moyal from `Lp.fourierTransformₗᵢ` and the
    a.e. agreement; `psibar` defined by its expansion; `lam1_succ`;
    `alternating_sum_choose_pow`; the preimage of the cube under `phaseEuclid`.
  - "Does not use ‖f‖ = 1 or κ < 1" is true.
  - The cost cell is incomplete (finding 2).
- Graph (own parser):
  - 52 nodes and 101 edges; 0 nodes whose EDGE set differs from DEPS ∪ ROUTES. Every ROUTES
    entry has a matching ROUTE_FOR. There are no dangling DEPS.
  - `thm:gram-projections`, `cor:quant.dist-sum` and `cor:quant.in-particular` are PROVED. Their
    LEAN_NOTEs quote the exact seal bodies.
  - `#cAc` is PROVED_HELPER with routes `#hs` (NOT_STARTED) and `#moyal`
    (PROVED_HELPER_BY_ROUTE).
  - `ext:moyal` is PROVED_HELPER and `eq:fwp` is REPLACED_BY_ROUTE. EXTERNAL_POLICY holds: every
    external node feeding a credited node is proved.
  - All 61 LEAN_REF names in the graph resolve (`/tmp/audit33/scratch/refs.lean`, rc=0).
  - Stale NOTE fields: finding 3.
- Docstrings:
  - Provider/Thm33 (l.11–31), Provider/Cor49Ineq, Provider/Cor49Card, Infra/GramBeta and
    Infra/ExpSum are accurate. The stale "added when that anchor is sealed" texts were removed in
    the diff.
  - Moyal wording: finding 4.
- Style: no line over 100 characters (counted in Unicode code points), no tabs and no trailing
  whitespace in any file of the diff.

| `name` | module | source lines | MATCH or DIFF | axioms | result |
|---|---|---|---|---|---|
| `HRT.posSemidef_projGram_sub_gramBeta` | HRTLean.Frozen.Thm33 | 395–411 (eq:beta) | MATCH (R2, R9, R10) | standard | PASS: PROVED |
| `HRT.sum_infDist_sq_ge_gramBeta` | HRTLean.Frozen.Cor49Ineq | 1110–1114 | MATCH (R2, R9) | standard | PASS: PROVED |
| `HRT.card_le_of_separated_subset_effExceptionalSet` | HRTLean.Frozen.Cor49Card | 1115–1116 | MATCH (R2, R9, R11, R12) | standard | PASS: PROVED |
| `HRT.Provider.posSemidef_projGram_sub_gramBeta` | HRTLean.Provider.Thm33 | 414–499, PR-14 | type == frozen | standard | PASS |
| `HRT.Provider.sum_infDist_sq_ge_gramBeta` | HRTLean.Provider.Cor49Ineq | 1118–1127, PR-13 | type == frozen | standard | PASS |
| `HRT.Provider.card_le_of_separated_subset_effExceptionalSet` | HRTLean.Provider.Cor49Card | 1129–1131 | type == frozen | standard | PASS |
| `HRT.Moyal.integral_conj_V_mul_V` | HRTLean.Infra.Moyal | ext:moyal (l.311–313) | helper | standard | PASS as helper |
| `HRT.Moyal.fourier_toLp_ae` | HRTLean.Infra.Moyal | PR-14 | helper | standard | PASS as helper |
| `HRT.Moyal.integral_norm_V_sq_mul_ech` | HRTLean.Infra.Moyal | PR-14 (a) | helper | standard | PASS as helper |
| `HRT.Moyal.sum_conj_mul_norm_stft_sq` | HRTLean.Infra.Moyal | eq:cAc (l.415–418) | helper | standard | PASS as helper |
| `HRT.gramBeta_eq`, `HRT.gramBeta_pos` | HRTLean.Infra.GramBeta | eq:beta | helper | standard | PASS as helper |
| `HRT.ExpSum.expSum_lower_bound` | HRTLean.Infra.ExpSum | 431–499, PR-14 (b) | helper | standard | PASS as helper |

"standard" means `propext`, `Classical.choice` and `Quot.sound`, as found by both
`#print axioms` and the independent constant walk.

```
DRAFT_ANCHORS: 1 (HRTLean/Frozen/Thm410.lean)
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_AND_AUDITED: 3 (HRT.posSemidef_projGram_sub_gramBeta, HRT.sum_infDist_sq_ge_gramBeta,
  HRT.card_le_of_separated_subset_effExceptionalSet)
```

VERDICT: PASS

## Resolutions (orchestrator, after the audit)

- Finding 1 (route rulings): one author-ruling request now covers PR-12, PR-13 and PR-14 together.
  The anchors stay credited PROVED; the frozen statements do not depend on the rulings.
- Finding 2: the PR-14 row in `docs/DEVIATIONS.md` now has a "Cost:" sentence ((eq:fwp) and the
  `C^{N−1}` smoothness of `φ`, L433, are not formalized), and S-2 says the same.
- Finding 3: the NOTE fields of `ext:moyal` and `eq:fwp` in `graph/DEPGRAPH.md` are updated.
- Finding 4: the `Infra/Moyal.lean` module docstring now says Parseval is between the frequency `ξ`
  and the time variable `t`.
- Findings 5, 7, 8: no change needed. Finding 6 (Character.lean missing from definition closures)
  stays open for the next manifest version bump.
