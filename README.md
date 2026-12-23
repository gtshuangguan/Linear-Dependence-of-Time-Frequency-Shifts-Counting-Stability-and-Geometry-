# Linear dependence of time-frequency shifts, formalized in Lean 4

A complete, machine-checked proof of the main theorems of

> S. Guan, K. A. Okoudjou and F. Ren, *Linear Dependence of Time-Frequency Shifts: Counting,
> Stability, and Geometry* https://arxiv.org/abs/2612.29997

(the version formalized is pinned as [source/arxiv_version.tex](source/arxiv_version.tex),
with its hash in [source/SHA256SUMS](source/SHA256SUMS)), together with the principal
intermediate results of the paper. The new results of the authors' draft of 23 December 2026
are proved too; see [The update of 23 December 2026](#the-update-of-23-december-2026).

For $z = (a,b) \in \mathbb R^d \times \mathbb R^d$, the time-frequency shift $\pi(z)$ acts on
$f \in L^2(\mathbb R^d)$ by $\pi(z)f(t) = e^{2\pi i b\cdot t} f(t-a)$. The
Heil–Ramanathan–Topiwala (HRT) conjecture asserted that finitely many distinct time-frequency
shifts of a nonzero function are always linearly independent, and counterexamples to it were
found in 2026. The paper measures how far linear independence can fail. For a subspace
$V \subset L^2(\mathbb R^d)$ of dimension $m$ it studies the exceptional set and its
effective version,

$$\mathcal E(f,V) = \lbrace z \in \mathbb R^{2d} : \pi(z)f \in V \rbrace, \qquad
\mathcal E_\varepsilon(f,V) = \lbrace z \in \mathbb R^{2d} : \text{dist}(\pi(z)f, V)
\le \varepsilon \rbrace .$$

It proves that $\mathcal E(f,V)$ has at most $m^2 - 1$ points, gives covering and volume
bounds for $\mathcal E_\varepsilon(f,V)$ that are uniform in $V$, with better exponents for the
Gaussian window, and describes how $\mathcal E_\varepsilon(f,V)$ shrinks to
$\mathcal E(f,V)$ as $\varepsilon \to 0$: at a polynomial rate in Hausdorff distance, and
near each nondegenerate exceptional point like a small ellipsoid.

The formalization is written in Lean 4 on top of Mathlib. It contains no `sorry` and uses no
axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). This holds
for the whole import closure of every public statement, including the vendored proof of the
Łojasiewicz gradient inequality and the TauCeti modules it uses.

## The main theorems

The four main theorems of the paper are Theorems A–D of its introduction. Each is a frozen
declaration in [HRTLean/Frozen](HRTLean/Frozen), one declaration per file, in the namespace
`HRT`; [HRTLean.lean](HRTLean.lean) imports the whole library. Throughout, $d \ge 1$,
$f \in L^2(\mathbb R^d)$, $V$ is a complex subspace of $L^2(\mathbb R^d)$, $\mathbb R^{2d}$
carries the Euclidean norm, $\lvert A \rvert$ is the Lebesgue measure of a set
$A \subset \mathbb R^{2d}$, and $V_f f(w) = \langle f, \pi(w) f \rangle$ is the short-time
Fourier transform.

**Theorem A** (Theorem 3.5), `HRT.exceptionalSet_encard_le` in
[HRTLean/Frozen/Thm35.lean](HRTLean/Frozen/Thm35.lean). If $f \ne 0$ and $\dim V = m \ge 2$,
then $\mathcal E(f,V)$ has at most $m^2 - 1$ points. The cardinality is `Set.encard`, so the
bound also says that $\mathcal E(f,V)$ is finite.

**Theorem B** (Theorem 4.10), `HRT.effExceptionalSet_cover_volume` in
[HRTLean/Frozen/Thm410.lean](HRTLean/Frozen/Thm410.lean). Let $m \ge 2$, $r > 0$ and
$0 < \kappa < 1$. There are $\varepsilon_0, C > 0$, depending only on $d, m, r, \kappa$, such
that for every $f$ with $\lVert f \rVert = 1$ and $\lvert V_f f(w) \rvert \ge \kappa$ for
$\lvert w \rvert \le r$, every $V$ of dimension at most $m$ and every
$0 < \varepsilon \le \varepsilon_0$, the set $\mathcal E_\varepsilon(f,V)$ is covered by at
most $m^2$ closed balls of radius $(\varepsilon/\varepsilon_0)^{1/m^2}$, and

$$\lvert \mathcal E_\varepsilon(f,V) \rvert \le C \varepsilon^{2d/m^2}.$$

Theorem B of the introduction is the case $\kappa = 1/2$.

**Theorem C** (Theorem 4.3), `HRT.effExceptionalSet_gaussWin_cover_volume` in
[HRTLean/Frozen/Thm43.lean](HRTLean/Frozen/Thm43.lean). Let
$g_d(x) = 2^{d/4} e^{-\pi \lvert x \rvert^2}$ and $m \ge 2$. There is
$\varepsilon_0 = \varepsilon_0(m) > 0$ and, for each $d$, a constant $C = C(d,m) > 0$ such
that for every $V$ of dimension at most $m$ and every $0 < \varepsilon \le \varepsilon_0$, the
set $\mathcal E_\varepsilon(g_d,V)$ is covered by at most $m$ closed balls of radius
$(\varepsilon/\varepsilon_0)^{1/m}$, and
$\lvert \mathcal E_\varepsilon(g_d,V) \rvert \le C \varepsilon^{2d/m}$. For $d = 1$ the
exponent is sharp: `HRT.exists_le_volume_effExceptionalSet_gaussWin` in
[HRTLean/Frozen/Thm43Sharp.lean](HRTLean/Frozen/Thm43Sharp.lean) gives a subspace with
$\lvert \mathcal E_\varepsilon(g_1,V) \rvert \ge c \varepsilon^{2/m}$ for small
$\varepsilon$.

**Theorem D** (Section 5). Let $m \ge 2$, $\lVert f \rVert = 1$, $\dim V = m$ and
$\mathcal E(f,V) \ne \emptyset$.

1. (Theorem 5.1) `HRT.hausdorffEDist_effExceptionalSet_le` in
   [HRTLean/Frozen/Thm51.lean](HRTLean/Frozen/Thm51.lean). With $r$ and $\kappa$ as in
   Theorem B, there are $C = C(d,m,r,\kappa) > 0$ and $\varepsilon_0 = \varepsilon_0(f,V) > 0$
   such that for $0 < \varepsilon < \varepsilon_0$

   $$d_H\bigl(\mathcal E(f,V), \mathcal E_\varepsilon(f,V)\bigr) \le C \varepsilon^{1/m^2}.$$

   For the Gaussian window the exponent improves to $1/m$ (Proposition 5.2,
   `HRT.hausdorffEDist_effExceptionalSet_gaussWin_le` in
   [HRTLean/Frozen/Prop52Rate.lean](HRTLean/Frozen/Prop52Rate.lean)), and $1/m$ is sharp in
   every dimension: some $m$-dimensional $V$ has $d_H \ge c \varepsilon^{1/m}$ for small
   $\varepsilon$ (`HRT.exists_le_hausdorffEDist_effExceptionalSet_gaussWin` in
   [HRTLean/Frozen/Prop52Sharp.lean](HRTLean/Frozen/Prop52Sharp.lean)).

2. (Proposition 5.3) `HRT.tendsto_hausdorffEDist_ellipsoid` in
   [HRTLean/Frozen/Prop53.lean](HRTLean/Frozen/Prop53.lean). Suppose also that
   $f \in H^1(\mathbb R^d)$, $\lvert x \rvert f \in L^2(\mathbb R^d)$, $z_0 \in \mathcal E(f,V)$,
   and the matrix $M_{z_0}$ (see [Definitions](#definitions)) is positive definite. Then there
   is $\rho > 0$ such that for every neighbourhood $U$ of $0$ inside the ball of radius $\rho$,
   as $\varepsilon \to 0^+$ the rescaled sets
   $\varepsilon^{-1}\bigl((\mathcal E_\varepsilon(f,V) \cap (z_0 + U)) - z_0\bigr)$ converge in
   Hausdorff distance to the ellipsoid
   $K_{M_{z_0}} = \lbrace y \in \mathbb R^{2d} : y^t M_{z_0} y \le 1 \rbrace$, and
   $\lvert \mathcal E_\varepsilon(f,V) \cap (z_0 + U) \rvert \sim \omega_{2d} (\det M_{z_0})^{-1/2} \varepsilon^{2d}$,
   where $\omega_{2d}$ is the volume of the unit ball of $\mathbb R^{2d}$.

3. (Corollary 5.4) `HRT.volume_effExceptionalSet_isEquivalent` in
   [HRTLean/Frozen/Cor54.lean](HRTLean/Frozen/Cor54.lean). Under the assumptions on $f$ in (2),
   if $M_{z_0}$ is positive definite at every $z_0 \in \mathcal E(f,V)$, then as
   $\varepsilon \to 0^+$

   $$\lvert \mathcal E_\varepsilon(f,V) \rvert \sim \omega_{2d}\, \varepsilon^{2d}
   \sum_{z_0 \in \mathcal E(f,V)} (\det M_{z_0})^{-1/2}.$$

Theorem 5.1 and the rate in Proposition 5.2 rely on the Łojasiewicz gradient inequality, which
the paper cites. Here it is proved in Lean (see
[Scope and differences from the paper](#scope-and-differences-from-the-paper)).

### The update of 23 December 2026

The draft of 23 December 2026 extends Section 3 of the paper. Its new results are proved in
Lean, without `sorry` and with the standard axioms only. The author approved the exact statements
on that day, and they are frozen like the others. Numbers in this section are those of the draft;
[docs/STATUS.md](docs/STATUS.md#numbering) translates the numbers used in the rest of this page.

**Lemma 3.8**, `HRT.exists_int_sympForm_eq`. If $\pi(z)f$ and $\pi(w)f$ are combinations of
shifts over $\Lambda_1$ and $\Lambda_2$ with nonzero coefficients, the shifts over
$\Lambda_1+\Lambda_2$ are independent, and $\lambda_0+\mu_0$ has only one representation in
$\Lambda_1+\Lambda_2$, then $\omega(z-\lambda_0, w-\mu_0)\in\mathbb Z$.

**Theorem 3.9**, `HRT.four_le_finrank_gaborSpan`, `HRT.countingFn_three` and
`HRT.iSup_countingFn_three`. For $0\ne f\in L^2(\mathbb R)$, any five distinct time-frequency
shifts of $f$ span a space of dimension at least four. Hence $N_{1,f}(3)=4$ if some four distinct
shifts of $f$ are dependent, and $N_{1,f}(3)=3$ otherwise.

**The limit of $N_{d,f}(m)/m$**, `HRT.tendsto_countingFn_div`. For every $0\ne f\in L^2(\mathbb R^d)$
the limit exists and equals the supremum over $m\ge1$. It is $1$ if every finite Gabor system
generated by $f$ is independent, and $\infty$ otherwise.

**Proposition 3.10**, `HRT.essExceptionalSet_eq_singleton`. Let $\Lambda$ lie in a translate of a
lattice, let $z$ be an essential exceptional point relative to $\Lambda$, and suppose that $w=0$ is
the only $w$ with $\omega(z-\lambda,w)\in\mathbb Z$ for every vertex $\lambda$ of the convex hull of
$\Lambda$. Then $z$ is the only essential exceptional point.

The other new statements (essential exceptional points and their counting function, spans of three
and four shifts, $N_{1,f}(m)\ge m+\lfloor m/3\rfloor$, the twelve-point configuration and
Example 6.2) are listed in [docs/STATUS.md](docs/STATUS.md).

The paper cites Linnell's theorem for these results. Here the case that is needed, points in a
translate of a lattice, is proved from scratch in every dimension
(`HRT.linearIndepOn_tfShift_of_lattice`), and so are the independence of shifts at collinear points
and of any three shifts. The counterexamples of the cited papers [7], [13] and [36] are not
formalized: the statements that use them take their conclusion as a hypothesis, and
$\sup_f N_{1,f}(3)=4$ is stated as "at most 4, with equality if and only if some $f\neq0$ has four
distinct dependent shifts".

### Definitions

The statements use the following definitions, all in
[HRTLean/Frozen/Defs](HRTLean/Frozen/Defs), one per file.

| Lean | Meaning |
|---|---|
| `Rd d`, `Phase d` | $\mathbb R^d$ as `EuclideanSpace ℝ (Fin d)`, and phase space $\mathbb R^{2d} = \mathbb R^d \times \mathbb R^d$ with the Euclidean norm (`WithLp 2`) |
| `L2 d` | $L^2(\mathbb R^d)$, complex valued, for Lebesgue measure (Mathlib's `Lp ℂ 2`) |
| `tfShift z` | $\pi(a,b) f(t) = e^{2\pi i b \cdot t} f(t-a)$ as a linear isometry of $L^2$, built from `translation` and `modulation` |
| `stft g f w` | $V_g f(w) = \langle f, \pi(w) g \rangle$, linear in $f$; in Mathlib's convention this is `inner ℂ (tfShift w g) f` |
| `exceptionalSet f V` | $\mathcal E(f,V) = \lbrace z : \pi(z) f \in V \rbrace$ |
| `effExceptionalSet f V ε` | $\mathcal E_\varepsilon(f,V) = \lbrace z : \text{dist}(\pi(z) f, V) \le \varepsilon \rbrace$ |
| `gaborSpan f Λ` | the span of the finite Gabor system $\lbrace \pi(z) f : z \in \Lambda \rbrace$ |
| `countingFn f m` | $N_{d,f}(m)$, the supremum in $\mathbb N \cup \lbrace \infty \rbrace$ of the number of points of $\mathcal E(f,V)$ over spans $V$ of finite Gabor systems with $\dim V = m$ |
| `projTF f z` | $P_z$, the orthogonal projection onto the span of $\pi(z) f$ |
| `dependentTuples f N` | $D_N(f)$, the $N$-tuples of points whose time-frequency shifts of $f$ are linearly dependent |
| `gramEig v` | the eigenvalues of the Gram matrix of $v_1, \dots, v_N$, in nonincreasing order, indexed from $0$ |
| `gramBeta d N r κ δ` | the explicit constant $\beta$ of Theorem 3.3 |
| `decayRadius f t` | $R_f(t) = \sup \lbrace \lvert w \rvert : \lvert V_f f(w) \rvert \ge t \rbrace$, in $[0, \infty]$ |
| `sigmaSep f m δ` | $\sigma_f(m,\delta)$, the infimum of $\lambda_{m+1}$ of the Gram matrices of $\delta$-separated configurations of $m+1$ points, in the extended reals |
| `gaussWin d` | $g_d(x) = 2^{d/4} e^{-\pi \lvert x \rvert^2}$ |
| `thetaGauss k δ` | $\Theta_k(\delta) = \sum_{\ell=0}^{k} \binom{k}{\ell}^2 \ell! / (\pi^\ell \delta^{2\ell})$ |
| `memH1 f` | $f \in H^1(\mathbb R^d)$, as Mathlib's Sobolev space $H^{1,2}$ of tempered distributions |
| `nondegMatrix f V z₀` | $M_{z_0}$, the real part of the Gram matrix of the partial derivatives at $0$ of $z \mapsto \pi(z_0 + z) f$ (Mathlib's `fderiv`), projected onto $V^\perp$ |
| `ellipsoid M` | $K_M = \lbrace y \in \mathbb R^{2d} : y^t M y \le 1 \rbrace$ |
| `hermiteSpan m` | $V_m$, the span of $x^k g_1(x)$ for $k < m$ (the span of the first $m$ Hermite functions) |
| `LojasiewiczGradientInequality` | the Łojasiewicz gradient inequality for real-analytic functions $\mathbb R^n \to \mathbb R$, as a proposition |

Sealed companion theorems check that these definitions mean what the table says:
`HRT.tfShift_apply_ae` (the pointwise formula for $\pi(z)$), `HRT.gramEig_spec` and
`HRT.gramEig_unique` (the eigenvalues), `HRT.decayRadius_lt_top` ($R_f(t) < \infty$),
`HRT.norm_gaussWin` ($\lVert g_d \rVert = 1$), `HRT.memH1_iff_lineDeriv` ($H^1$ by weak
derivatives, the paper's definition) and `HRT.finrank_hermiteSpan` ($\dim V_m = m$). The frozen
docstring of `LojasiewiczGradientInequality` predates the proof described below; the
proposition is proved as `HRT.Loj.lojasiewiczGradientInequality`.

## Scope and differences from the paper

- **Conventions.** Every statement assumes $d \ge 1$. Cardinalities are `Set.encard`, so upper bounds also assert
  finiteness; "dimension $m$" is `Module.finrank ℂ V = m`; Hausdorff distances are Mathlib's
  `hausdorffEDist`, with values in $[0,\infty]$; "$\sim$" is `Asymptotics.IsEquivalent` along
  $\varepsilon \to 0^+$. The dependence of each constant is encoded by the order of the
  quantifiers. All 26 such readings (D-1 to D-26) were ruled by the author and are listed in
  [docs/DEVIATIONS.md](docs/DEVIATIONS.md).
- **Aliases.** Theorems A–D are the numbered results above (Theorem B is Theorem 4.10 at
  $\kappa = 1/2$, and Theorem D (1) is Theorem 5.1 at $\kappa = 1/2$ with Proposition 5.2).
  Corollary 3.7 is the same statement as Theorem 3.5 and is not stated separately (finding E-1
  in [docs/ERRATA.md](docs/ERRATA.md), editorial).
- **Slightly stronger forms.** Theorem 3.3 is stated with the explicit constant $\beta$ rather
  than "there exists $\beta$", and Proposition 5.5 is stated for every finite set of points.
- **Different proofs.** In 23 places (routes PR-1 to PR-23) the formal proof takes a different
  route from the printed one, mostly because Mathlib has no Hilbert–Schmidt operators, trace on
  $L^2$, Fock space or Hermite functions. Each frozen statement is unchanged, and the author
  approved each route. Several facts that the paper cites are proved here rather than assumed:
  Ky Fan's maximum principle in the form needed (PR-9), the fact about reciprocals of
  exponential polynomials in Theorem 3.5 (PR-4), Moyal's identity (PR-14), and the linear
  independence of finite Gabor systems of $g_d$ (PR-18).
- **Łojasiewicz gradient inequality.** The paper cites it for Theorem 5.1 and Proposition 5.2.
  It is frozen as the proposition `LojasiewiczGradientInequality`, and both results are also
  stated with it as a hypothesis (the `_of_lojasiewicz` declarations). It is then proved from
  `Real.exists_lojasiewicz_gradient_of_analyticAt` in the PaperLib library of Google DeepMind's
  [formal-papers](https://github.com/google-deepmind/formal-papers), vendored in
  [vendor/PaperLib](vendor/PaperLib) with six porting fixes (route PR-23), so Theorem D is
  unconditional.
- **Not formalized.** Section 6 (numerical experiments), Lemma 4.5 (no formal proof needs it
  after routes PR-11 and PR-12), the Hilbert–Schmidt Plancherel identity (eq:fwp), the exact
  asymptotics in Remark 4.4, the statement that $\mathcal E_\varepsilon(g_1,V_m)$ is a disk,
  and the source's explicit constants where a route gives others (PR-16, PR-17). The scope
  rows S-1 to S-4 in [docs/DEVIATIONS.md](docs/DEVIATIONS.md) list what is used only as a proof
  step.

## Repository layout

| Path | Contents |
|---|---|
| [HRTLean/Frozen](HRTLean/Frozen) | The public statements: 81 author-approved declarations (the definitions in `Defs`, then the theorems), one per file. Each theorem's proof is a single `by exact` of its provider |
| [HRTLean/Provider](HRTLean/Provider) | The proofs of the public statements |
| [HRTLean/Infra](HRTLean/Infra) | The supporting library, by topic (`Moyal`, `ExpSum`, `Gabor`, `GaussGram`, `Packing`, `Lojasiewicz`, …) |
| [vendor/PaperLib](vendor/PaperLib) | The Łojasiewicz gradient inequality from Google DeepMind's formal-papers (Apache-2.0); [NOTICE.md](vendor/PaperLib/NOTICE.md) lists the porting fixes. Only `HRTLean/Infra/LojasiewiczProof.lean` imports it |
| [manifest/frozen-anchors.json](manifest/frozen-anchors.json) | For each frozen declaration: source lines (pages for the update of 23 December 2026), hashes of the frozen text and of the elaborated statement, and the author approval |
| [graph](graph) | Dependency graph of the paper's results and its coverage manifest |
| [docs](docs) | Rulings and deviations, errata, approval records, audits, and [STATUS.md](docs/STATUS.md) with the status of every declaration |
| [scripts](scripts) | Guards from LeanAutoformalizationSkills, and the ABI and trust-base checks |
| [source](source) | The pinned LaTeX source of the paper and its hash |

The project's own library has 148 Lean files and about 17,500 lines; the vendored PaperLib adds
41 files and about 30,800 lines. Every file is in Lean's module system, and none is longer than
1,500 lines.

Principal intermediate results, stated in [HRTLean/Frozen](HRTLean/Frozen) and proved in full:

| Paper | Lean |
|---|---|
| Lemma 2.2, Gram eigenvalues and distances to a subspace | `HRT.gramEig_le_sum_infDist_sq` |
| Proposition 3.1, rank-one projections onto distinct shifts are independent | `HRT.projTF_linearIndependent` |
| Theorem 3.3, lower bound for the Gram matrix of the projections | `HRT.posSemidef_projGram_sub_gramBeta` |
| Corollary 3.6, dependent configurations are closed and null | `HRT.dependentTuples_isClosed_measure_zero` |
| Corollary 3.8, $N \ge 2$ shifts span dimension at least $\lceil \sqrt{N+1} \rceil$ | `HRT.ceil_sqrt_le_finrank_gaborSpan` |
| Proposition 3.9, superadditivity of $N_{d,f}$ | `HRT.countingFn_superadditive` |
| Proposition 4.1, localization around the generating shifts | `HRT.effExceptionalSet_subset_iUnion_closedEBall` |
| Proposition 4.2, Gram eigenvalues for the Gaussian | `HRT.inv_le_gramEig_gaussWin`, `HRT.exists_gramEig_gaussWin_le` |
| Proposition 4.6, linear independence and coverings | `HRT.tfae_linearIndependent_sigmaSep_cover` |
| Theorem 4.7, covering and volume from $\sigma_f$ | `HRT.effExceptionalSet_cover_volume_of_sigmaSep` |
| Proposition 4.8, $N_{d,f}(m)$ as a covering number | `HRT.countingFn_eq_least_cover` |
| Corollary 4.9 | `HRT.sum_infDist_sq_ge_gramBeta`, `HRT.card_le_of_separated_subset_effExceptionalSet` |
| Proposition 5.5, nondegeneracy for Gaussian shifts | `HRT.exceptionalSet_gaborSpan_gaussWin` |
| Spans of Gaussian shifts: $d_H$ of order $\varepsilon$, volume asymptotics | `HRT.hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin` |
| $M_0 = 0$ for the Hermite span $V_m$ | `HRT.nondegMatrix_hermiteSpan_eq_zero` |
| Theorem 5.1 and Proposition 5.2 assuming Łojasiewicz | `HRT.hausdorffEDist_effExceptionalSet_le_of_lojasiewicz`, `HRT.hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz` |

## How the statements are checked

There is no standalone challenge file. The statements are protected as follows.

- **Frozen statements.** Each public declaration was drafted from the pinned source (the 21 of the
  update from the draft of 23 December 2026), checked against the paper by an independent statement
  audit, approved by the author, and then frozen. The manifest records a hash of the frozen text, which `check_frozen_anchors.py` checks, and a
  hash of each elaborated statement (`abi_sha256`), which `compute_abi.py` recomputes for
  comparison. A proof enters a frozen file only as `by exact HRT.Provider.<name> …`.
- **Seal audits.** After each proof, an independent refute-first audit checked the statement,
  the proof's import closure and its axioms. The records are in [docs/audits](docs/audits).
- **Trust base.** `check_trust_base.py` scans `HRTLean/` and `vendor/` for `native_decide`,
  `implemented_by`, `@[extern]`, `unsafe`, `debug.` options and reduction axioms; walks the
  constant closure of every frozen declaration and fails on any axiom other than the standard
  three; and with `--replay` rechecks in Lean's kernel, with `leanchecker`, each of the 310
  modules outside Lean core and Mathlib that supplies a constant (from HRTLean, PaperLib and
  TauCeti).
- **Dependency graph.** [graph/DEPGRAPH.md](graph/DEPGRAPH.md) maps the results of the pinned
  version to their dependencies and to the Lean declarations (the new results of the 23 December
  draft are not in it); it passed an independent topology review
  ([record](docs/audits/2026-12-20-graph-topology-review.md)).

## Building and checking

Install [elan](https://github.com/leanprover/elan), then from the repository root:

```sh
lake exe cache get   # download the Mathlib build cache
lake build           # build the library
```

The toolchain is `leanprover/lean4:v4.37.1` with Mathlib `v4.37.1` and TauCeti `v4.37.0`.
Mathlib's cache does not cover TauCeti. TauCeti's lakefile names a cache of its own
(`lake cache get --package=TauCeti`, not tested here); without it, the first `lake build` also
compiles the TauCeti modules that the vendored proof imports. After that, a clean build of the project's own 158
modules (before the update) takes about 3 minutes on a 4-core machine. To print the axioms of the main theorems:

```sh
cat > /tmp/Axioms.lean <<'EOF'
import HRTLean
#print axioms HRT.exceptionalSet_encard_le
#print axioms HRT.effExceptionalSet_cover_volume
#print axioms HRT.effExceptionalSet_gaussWin_cover_volume
#print axioms HRT.hausdorffEDist_effExceptionalSet_le
#print axioms HRT.tendsto_hausdorffEDist_ellipsoid
#print axioms HRT.volume_effExceptionalSet_isEquivalent
EOF
lake env lean /tmp/Axioms.lean
```

Each line reports `[propext, Classical.choice, Quot.sound]`. The guards:

```sh
python3 scripts/check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json
python3 scripts/check_lean_modules.py --root .
python3 scripts/check_duplicate_names.py --root . --library HRTLean
python3 scripts/proof_depgraph.py --db graph/DEPGRAPH.md --manifest graph/DEPGRAPH_COVERAGE.md \
  --source-root . --require-reviewed --require-complete-coverage --require-all-reachable --check
python3 scripts/compute_abi.py manifest/frozen-anchors.json   # compare with abi_sha256
python3 scripts/check_trust_base.py --replay                  # about 25 to 45 minutes
```

## How this formalization was made

The Lean code was written by Claude Opus 5.5 under the supervision of Shuang Guan, who approved
every frozen statement, every ruling on how to read the paper, and every proof route that
departs from the printed argument. The work followed the frozen-anchor workflow of Scott
Armstrong's [LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills).
The statement audits, seal audits and graph review were done by independent reviewer agents,
separate from the agent that wrote the proofs. The vendored Łojasiewicz proof is from Google
DeepMind's formal-papers, whose formalizations upstream describes as AI-generated; Lean's kernel
rechecks it here. The project took about two days (18–20 December 2026). The update of
23 December 2026 was written by Claude Opus 5.6, with the same kind of independent audits. The status of every
declaration, with its rulings and audit records, is in [docs/STATUS.md](docs/STATUS.md).

## Authors and citation

The paper is by Shuang Guan, Kasso A. Okoudjou and Feibai Ren. If you use this formalization,
please cite the paper.

## Acknowledgements

Built on Lean 4, Mathlib and Lake. The Łojasiewicz gradient inequality comes from the PaperLib
library of Google DeepMind's formal-papers and uses the TauCeti library. The guard scripts and
the workflow come from Scott Armstrong's LeanAutoformalizationSkills.

## License

No license has been chosen yet for the project's own code. Third-party code keeps its license:
[vendor/PaperLib](vendor/PaperLib) is Apache-2.0 (see its `LICENSE` and `NOTICE.md`), and the
scripts from LeanAutoformalizationSkills are CC BY 4.0 (see
[scripts/THIRD_PARTY_NOTICES.md](scripts/THIRD_PARTY_NOTICES.md)).
