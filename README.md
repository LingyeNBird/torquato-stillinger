# Formal Disproof of the Original Torquato–Stillinger (2003) Conjecture in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25225714.svg)](https://doi.org/10.5281/zenodo.25225714)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0%20%2B%20Mathlib4-blue)](lean-toolchain)
[![Audit](https://img.shields.io/badge/Audit-168%2F168%20Pure%20Kernel%20(0%20sorry)-brightgreen)](Audit.lean)

**Author:** Zhaoting Ye (Independent Researcher, ORCID [`0009-0006-8457-0482`](https://orcid.org/0009-0006-8457-0482), `lingyenbird@qq.com`)  
**Archival DOI (Zenodo):** [`10.5281/zenodo.25225714`](https://doi.org/10.5281/zenodo.25225714) (concept DOI; `v1.0`: [`10.5281/zenodo.25225715`](https://doi.org/10.5281/zenodo.25225715))  
**Companion Manuscript:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex), [`paper/sections/`](paper/sections/), [`paper/references.bib`](paper/references.bib))

A complete, pure-kernel **Lean 4** (`v4.36.0` + Mathlib4) formalization disproving the **original Torquato–Stillinger conjecture** on sphere packings and hyperuniformity (Torquato & Stillinger, *Phys. Rev. E* **68**, 041113, 2003):

> *"An attractive postulate would be that all strictly jammed saturated infinite packings of identical spheres are hyperuniform."* (No dimension restriction is stated in Torquato & Stillinger 2003, where both 2D and 3D packings are discussed.)

We construct an explicit uncountable family `Sigma7Packing ω ⊆ ℝ²` (indexed by arbitrary bi-infinite binary sequences `ω : ℤ → Bool`) of identical unit-diameter spheres built from $\Sigma 7$ twin-boundary triangular-lattice slabs of two distinct densities. Every member of the family is proved to be **infinite**, **non-overlapping**, **uniformly saturated**, and **strictly jammed** (locally, collectively, and globally against all non-volume-increasing macroscopic linear strains and bounded microscopic rearrangements, plus finite-periodic torus DTSC strict jamming for every periodic member, horizontally $M_0 L$-periodic vertically decaying strict jamming for every $M_0 \ge 1$, and a $C^1$ hard-sphere deformation curve corollary), while our primary linearly repetitive substitution packing (`omegaSub`, with true **uniform Banach density** at explicit rate $O(M^{\beta-1})$ and exact $\sigma^2(R_j) \asymp R_j^{2+2\beta}$), an explicit **deterministic** warmup (`ω_run`, with centered-box density $\approx 1.0398$ and $\Omega(R^4)$ variance), and an **i.i.d. Bernoulli random slab ensemble** (formalized both via finite-window truncations and as a single **stationary bi-infinite point process** via Palm inversion, $\Omega(R^3)$ variance) all refute hyperuniformity.

Across the entire repository, all **102 library modules** (**41,292 lines** of Lean 4 under `TorquatoStillinger/`, including the 11 core 2D modules of 14,425 lines, 13 `NonPisot/` modules of 4,230 lines, and 6 `Laminate3DGeneric/` modules of 2,806 lines) plus `TorquatoStillinger.lean` and `Solution.lean` compile with **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms** — all **168 named declarations** in the curated axiom-audit list [`Audit.lean`](Audit.lean) depend exclusively on Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]`.

---

## Mathematical Overview

### 1. The $\Sigma 7$ Twin-Slab Packing Family (`Sigma7Packing ω`)

Working with unit-diameter disks (radius $1/2$, pairwise center distance $\ge 1$) in $\mathbb{R}^2$ — bridged via the exact isometry `vec2ToEuc : Vec2 → EuclideanSpace ℝ (Fin 2)` — we stack horizontal crystal slabs of common horizontal period $L = \sqrt{7}$ formed by alternating $U$-oriented and $D$-oriented triangular lattice strips separated by exact $\Sigma 7$ coincidence-site-lattice (CSL) twin boundaries:

- **Block A (`ω n = false`, $H_A = 6$)**: $6$ layers of $U$-slab + $6$ layers of $D$-slab ($12$ spheres per period), with block height and number density
  $$h_A = \frac{\sqrt{3}(4 + 2\sqrt{2})}{\sqrt{7}} \approx 4.470, \qquad \rho_A = \frac{12}{L\, h_A} = \frac{12}{\sqrt{3}(4 + 2\sqrt{2})} \approx 1.0146 < 1.02.$$
- **Block B (`ω n = true`, $H_B = 9$)**: $9$ layers of $U$-slab + $9$ layers of $D$-slab ($18$ spheres per period), with block height and number density
  $$h_B = \frac{\sqrt{3}(7 + 2\sqrt{2})}{\sqrt{7}} \approx 6.434, \qquad \rho_B = \frac{18}{L\, h_B} = \frac{18}{\sqrt{3}(7 + 2\sqrt{2})} \approx 1.0574 > 1.05.$$

For **every** sequence `ω : ℤ → Bool`, the packing `Sigma7Packing ω` satisfies:

1. **Infinite valid unit-diameter sphere packing** (`sigma7_isSpherePacking`, `sigma7_infinite`): distinct centers have Euclidean distance $\ge 1$.
2. **Uniform saturation** (`sigma7_isUniformlySaturated`, `sigma7_isSaturated`): every point of $\mathbb{R}^2$ lies within squared distance $\le 3/4 < 1$ of some sphere center ($R_{\mathrm{cov}} \le \sqrt{3}/2 < 1$), so no additional unit-diameter sphere can be inserted anywhere.
3. **Strict positive isotropic self-stress** (`equilibrium_at_site`, `block_stress_isotropic`): explicit contact weights $w_{ij} \in \mathbb{Q}(\sqrt{2}) \cap [1/2,\, 7\sqrt{2}/4]$ satisfy exact force balance at every sphere center and yield an exact isotropic block stress tensor $\sum w_{ij}\langle e_{ij}, A e_{ij}\rangle = \sqrt{3}\, L h_{\omega(n)}\operatorname{tr}(A)$.
4. **Local, collective, and global strict jamming** (`sigma7_locallyJammed`, `sigma7_collectivelyJammed`, `sigma7_globallyStrictlyJammed`, `sigma7_strictlyJammed`, `sigma7_strictlyJammed_of_curve`): zero rattlers, finite-subset rigidity, and global macroscopic stability — any infinitesimal flex $v(p) = A p + u(p)$ with $\operatorname{tr}(A) \le 0$ and bounded microscopic rearrangement $u$ forces $A + A^\top = 0$ (infinitesimal rigid rotation only).

### 2. Two Independent Non-Hyperuniform Counterexamples

1. **Deterministic Counterexample (`ω_run`, giant $\Omega(R^4)$ number variance)**:
   Define `ω_run n := decide (r * r + r ≤ n.natAbs)` with $r = \lfloor \sqrt{|n|} \rfloor$, producing alternating pure Block A runs $[r^2, r^2+r)$ and pure Block B runs $[r^2+r, (r+1)^2)$.
   - **Centered-box density** (`omega_run_has_uniform_density`):
     $$\lim_{M \to \infty} \frac{\lvert X \cap [-M, M]^2 \rvert}{(2M)^2} = \bar\rho = \frac{30}{L(h_A + h_B)} \approx 1.0398.$$
   - **Giant $\Omega(R^4)$ spatial number variance** (`omega_run_variance_lower_bound`, `omega_run_not_hyperuniform`): for every $R \ge 4000$ and every candidate mean $\mu \in \mathbb{R}$, there exists $M_0$ such that for all $M \ge M_0$,
     $$\frac{1}{(2M)^2}\int_{[-M, M]^2} \bigl(N(x, R) - \mu\bigr)^2\,dx \ge \frac{1}{100000}\,R^4.$$
   - Infinitude, separation ($\operatorname{dist} \ge 1$), and uniform saturation (covering radius $< 1$) are directly transported via the exact isometry `vec2ToEuc` to Mathlib's `EuclideanSpace ℝ (Fin 2)` in `disproof_original_torquato_stillinger_euclidean` (with strict jamming, centered-box density, and `¬ IsHyperuniformDeterministic` on the isometric preimage `X`).

2. **i.i.d. Bernoulli Random Slab Ensemble & Stationary Bi-Infinite Point Process (giant $\Omega(R^3)$ number variance)**:
   - *Finite-window truncation* (`NonHyperuniform.lean`, `disproof_original_torquato_stillinger_random`): sampling `ξ : Fin (2 * numBlocksForR R) → Bool` uniformly at random together with an independent uniform horizontal phase $x_0 \in [0, L)$, **every realization** `Sigma7Packing (extendSeq M ξ)` is infinite, non-overlapping, uniformly saturated, and strictly jammed, while for all $R \ge 10^8$, $\operatorname{Var}(N(B_R)) \ge R^3 / 1000$.
   - *Single stationary bi-infinite point process via Palm inversion* (`StationaryBernoulli.lean`, `disproof_stationary_bernoulli`): drawing the straddling block $\omega_0$ with length-biased weights $h_A/(h_A+h_B),\, h_B/(h_A+h_B)$, $(\omega_n)_{n \ne 0}$ i.i.d. $\mathrm{Bernoulli}(1/2)$, $y_0 \sim \mathrm{Unif}[0, h(\omega_0))$, and $x_0 \sim \mathrm{Unif}[0, L)$ defines a single fixed translation-invariant probability measure (`statMeasure_isProbabilityMeasure`, `statMeasure_shift_measurePreserving`, `statPacking_shift`) of exact intensity $\bar\rho_{\mathrm{run}} = 30/(L(h_A + h_B))$ (`statBallCount_mean`) whose every realization is strictly jammed and uniformly saturated (`statPacking_universal`), with $\operatorname{Var}(N_\Phi(B(x, R))) \ge R^3 / 1000$ for all $R \ge 10^8$ (`stationary_bernoulli_var_ge_cubic`, `stationary_bernoulli_not_hyperuniform`).

---

## Extension: A Repetitive (Non-Pisot Substitution) Counterexample

`TorquatoStillinger/NonPisot/` (13 modules, 4,230 lines, zero `sorry`) formalizes our primary,
structurally stronger counterexample. The slab order is the fixed point `uSeq` of the
**non-Pisot substitution** `σ : a ↦ abbbb, b ↦ a` (eigenvalues `λ₁,₂ = (1 ± √17)/2`, `|λ₂| > 1`):
every finite pattern recurs with bounded gaps, so the twin boundaries are a regular structural
feature rather than isolated defects.

**Headline theorem** `disproof_nonPisot_substitution`: `Sigma7Packing omegaSub` (with
`omegaSub n = uSeq n` for `n ≥ 0`) is infinite, non-overlapping, uniformly saturated and strictly
jammed, and for every even `j ≥ 20`, every `μ`, and all large `M`,

$$\mathrm{boxSpatialVar}\bigl(X, M, R_j, \mu\bigr) \ge \frac{1}{50000}\Bigl(\frac{18\,\lambda_2^{\,j}\lambda_1^{\,j}}{L}\Bigr)^2,
\qquad R_j = 60\,\lambda_1^{\,j},$$

i.e. `σ²(R_j) ≳ R_j^{2+2β}` with `β = ln|λ₂| / ln λ₁ ≈ 0.4738`; hence `¬ IsHyperuniformDeterministic`.

Proof architecture (see `notes/nonpisot_counterexample.md`):

| Module | Content |
|---|---|
| `Constants` | `λ₁,₂`, row density `λ̄`, excess functional `ψ` (a left `λ₂`-eigenvector), PF length split |
| `Substitution` | `σ^j`, exact supertile excess `λ₂^j ψ_x`, strict-prefix bound `K_j ≤ |λ₂|^j P/(|λ₂|−1)`, fixed point |
| `RowCount` | `|ballCount − Σ_rows chordLen| ≤ 18` per block meeting the strip |
| `BlockReduce` | rows → `λ̄∫chordLen + Σ ψ·F(Y_{n+1}) + O(R)` (monotone split `F = F₁ + F₂`) |
| `Supertile` | occurrence transfer, word-level Abel summation, rescaling to the renormalised sum `MTn` |
| `CertBase`, `Certificates` | rational enclosures; two finite certificates (28- and 21-letter words), generated by `scripts/gen_certificates.py` |
| `Occurrences`, `CountBounds` | bounded-gap occurrences (`decide +kernel`), pointwise two-sided count estimate |
| `Main` | positive-density strips, box-integral lower bound, final theorems |
| `Repetitive` | two-sided legality, uniform & linear repetitivity of `omegaSub` |
| `PackingRepetitive` | patch transfer, Delone repetitivity of the packing, repetitive headline |
| `BanachDensity` | uniform Banach density `ρ̄_sub ≈ 1.0442` at sharp rate `O(M^{β-1})`, Palomar witness bundle `disproof_nonPisot_banach_repetitive` |

**Repetitivity** (`Repetitive`, `PackingRepetitive`): the *two-sided* sequence `omegaSub`
(`σ²`-fixed point around the legal seed `b.a`) is proved legal (every window is a factor of some
`σ^j(a)`) and **linearly repetitive** — every word of length `n ≥ 1` occurs in every window of
length `6250 n` — so its hull is minimal and uniquely ergodic by standard symbolic dynamics
(Durand 2000; Lagarias–Pleasants 2003, cited from the literature and not formalized in Lean). The
rigid block structure then gives **Delone repetitivity of the point set**: for every `R` there is
`ρ` such that every `R`-patch of `Sigma7Packing omegaSub` reappears, as an exact translate, within
`ρ` of every point. `disproof_nonPisot_repetitive` bundles: infinite, non-overlapping, uniformly
saturated, strictly jammed, linearly repetitive, repetitive point set, and **not hyperuniform**
(and `disproof_nonPisot_banach_repetitive` adds uniform Banach density `ρ̄_sub ≈ 1.0442` and
horizontally periodic, vertically decaying strict jamming).

Numerical scans across two-letter substitutions are in `experiments/` (`variance_scan.py`); the
Pisot (`|λ₂| < 1`) and critical (`|λ₂| = 1`) directions are formalized in `TorquatoStillinger/Pisot/`
below.

---

## Extension: Hyperuniformity Criterion (Pisot Direction)

`TorquatoStillinger/Pisot/` (33 modules, 8,822 lines covering the hyperuniformity criterion, critical case, and variance-rate modules below; zero `sorry`) proves the converse direction
for Σ7 laminates. Write the disk count as `N - μ = A(x₂) + E(x)`, where `A` sums the row chords
against the mean and `E` is the exact lattice-point (sawtooth) error.

* **Horizontal part, for every slab order** (`horizontal_bound`): for `M = N₀L/2 ≥ R ≥ 1`,
  the box average of `E²` is at most `8000 R^{3/2}`. The proof uses the exact (a.e.) identity
  `#row ∩ disk = 2w - s(u+w) + s(u-w)`, the sawtooth correlation `∫₀¹ s(u+p)s(u+q) = B̃₂(p-q)/2`,
  and a van der Corput first-derivative test `|∫κ(f)| ≤ 1/(16λ)` for the chord phases.
* **Vertical part** (`vertical_oR`): under `VertHyp ω λ`, `|A(y)| ≤ ηR` uniformly in `y` for
  large `R`. `VertHyp ω λ` requires bounded `ψ_λ`-discrepancy, bounded height discrepancy, and
  uniform Cesàro means of `W_n = m_λ(ω_n) - S_{n+1} h(ω_n)`. The proof uses block Taylor estimates
  in the bulk, monotone edges, and Abel summation against the monotone `G'`.
* **Criterion** (`hyperuniform_of_vertHyp`): `VertHyp ω λ ⇒ IsHyperuniformDeterministic`.
* **(B)+(U) criterion** (`hyperuniform_of_bounded_uniform`): if the `ψ_λ`-primitive `S` is bounded
  and has a uniform Cesàro mean (and `ψ_λ(a) ≠ ψ_λ(b)`), the packing is hyperuniform.
* **Instances**:
  * `periodic_hyperuniform` (the order `(AB)^ℤ`) and `thueMorse_hyperuniform` (the two-sided
    Thue–Morse order, a substitution with `λ₂ = 0`), both via the pair-balanced criterion
    `vertHyp_of_pairs`;
  * `fibonacci_hyperuniform`: the two-sided Fibonacci order (`a ↦ ab, b ↦ a`, `λ₂ = (1-√5)/2`).
    (B) follows from the prefix bound `|Σψ| ≤ P/(1-|λ₂|)`. (U) follows from geometric convergence
    of the supertile averages (`qF_limit`) and a supertile window decomposition (`tiles_window`).

Together with the non-Pisot theorem, this gives formalized witnesses on both sides of the
threshold `|λ₂| = 1`: non-hyperuniform for `abbbb/a` (`|λ₂| ≈ 1.5616`) and hyperuniform for
Fibonacci (`|λ₂| ≈ 0.6180`), Thue–Morse (`λ₂ = 0`), and periodic orders. Note that `|λ₂| = 1` does
not automatically destroy hyperuniformity without non-degeneracy assumptions (for example,
`a ↦ aba, b ↦ bab` has `λ₂ = 1` yet yields the periodic hyperuniform sequence `(ab)^ℤ`); the
general non-degenerate two-letter classification is formulated as Conjecture 4.5 (`[Heur]`) in
`paper/main.pdf`.

---

## Extension: The Critical Case |λ₂| = 1

`periodDoubling_not_hyperuniform` (`Pisot/PeriodDoubling`, `ProfileTools`, `PDGap`, `PDBound`,
`PDVariance`, `PDFinal`, `PDMain`): the Σ7 laminate ordered by the two-sided **period-doubling**
sequence (`a ↦ ab, b ↦ aa`, `λ₂ = -1`) is **not** hyperuniform, although its slab order is
limit-periodic (Toeplitz) and has pure point diffraction (classical Toeplitz theory, not formalized
in Lean).

The proof pairs windows whose slab words differ in exactly one block, with Toeplitz shift
invariance. The exact identity gives a vertical gap `(ψ_b - ψ_a) G(z*) = Θ(R)` up to
`O(√R log R)`, and the horizontal sawtooth part is absorbed by `horizontal_bound_general`. Hence
`boxSpatialVar ≥ c R²` along `R = 4^{N-2}`.

Together with the earlier results, all three spectral regimes of two-letter substitution laminates
are witnessed in Lean: non-hyperuniform for `abbbb/a` (`|λ₂| > 1`), non-hyperuniform at criticality
for period doubling (`|λ₂| = 1`), and hyperuniform for Fibonacci / Thue–Morse / periodic
(`|λ₂| < 1`), alongside the degenerate `|λ₂| = 1` hyperuniform example `a ↦ aba, b ↦ bab`
(Conjecture 4.5 in `paper/main.pdf`). See `notes/critical_case.md`.

**Exact orders.** The non-hyperuniform cases have exactly determined variance growth:

| `|λ₂|` | example | Lean | variance |
|---|---|---|---|
| > 1 | `abbbb/a` | `nonPisot_variance_order` | `σ²(R_j) ≍ (λ₁^j |λ₂|^j)² = R^{2+2β}` |
| = 1 | period doubling | `periodDoubling_variance_order` | `σ²(R) ≍ R²` (upper bound for all large `R`, lower bound along `R → ∞`) |
| < 1 | periodic `ABAB…`, Thue–Morse | `periodic_variance_rate`, `thueMorse_variance_rate` | `σ²(R) = O(R^{3/2})` |
| < 1 | Fibonacci | `fibonacci_variance_rate` | `σ²(R) = O(R^{3/2} log² R)` |

On the hyperuniform side (`Pisot/PisotRate`, `FibRate`, `PisotRateLog`), bounded (resp. logarithmic)
second-order windows `Σ (S - S̄)` give a vertical part `O(R^{3/4})` (resp. `O(R^{3/4} log R)`); the
horizontal part is `O(R^{3/2})`. For Fibonacci, prefix sums inside a level-`k` supertile grow linearly
in `k`, since tile starts carry `|S| ≲ r^k` and tiles have length `≲ φ^k` with `r φ = 1`. Numerically
all three are `σ² ≈ R`, so the exponent `3/2` comes from the method, not from the packing.

The critical upper bound (`Pisot/BVRiemann`, `PDSharp`, `PDSharpMain`) removes the `log² R` of a
direct Abel estimate (`PDOrder`). It uses an exact supertile recursion `J_k = J_{k+1} - E_k`, the
uniform bound `|Ψ_k| ≤ (4/3) dψ` on supertile `ψ`-sums, and a Riemann + Abel split of each `E_k`.
The split relies on a monotone decomposition of the shifted chord difference, giving
`|E_k| ≲ (1 + K - k) √(R 2^k)`, which sums geometrically to `O(R)`.

---

## Extension: Three Dimensions — a Pisot Laminate That Is Not Hyperuniform

`lam3D_not_hyperuniform` (`TorquatoStillinger/Laminate3D/`). Copies of the periodic Σ7 laminate,
used as planes, are stacked at the heights of the fixed point of the **Pisot** substitution
`a ↦ aaaaab, b ↦ ab` (`λ₂ = 3 - √5`; pure point spectrum by Barge–Diamond 2002 and
Hollander–Solomyak 2003, cited from the literature and not formalized in Lean). The resulting 3D
point set, a packing of unit-diameter spheres, is **not** hyperuniform: along `R = λ₁^K R₀`,
`σ²(R) ≳ λ₁^{4K} λ₂^{2K} = R^{4+2β}` with `4 + 2β ≈ 3.67 > 3`. Whereas our formalized 2D Pisot
witnesses (Thue–Morse, Fibonacci, and every 2D laminate satisfying `(B)+(U)`) are hyperuniform,
in 3D even pure-point Pisot laminates can fail hyperuniformity, so the criterion depends on the
dimension. The conjectured non-degenerate threshold is `|λ₂| < λ₁^{1 - d/2}`, which matches the
1D scaling threshold (`√λ₁`) of Oğuz et al. (2019) and our witnessed 2D (`1`) and 3D (`λ₁^{-1/2}`)
regimes.

The proof has three ingredients:

* exact closed forms of the supertile moments (generated `linear_combination` certificates);
* an exact identity for the difference of two aligned centre windows,
  `λ₂^K λ₁^{2K} ((57+25√5) λ₁^K + 1 + √5)`, with all bias modes cancelling;
* the explicit 2D periodic rate `O(ρ^{3/2})` for the in-plane errors, combined with Fubini on the
  3D box.

Saturation and jamming are not claimed for these aligned 3D planar laminates (for our 3D
`Σ7`-twist FCC construction with computer-assisted `[CA]+[Math]` jamming/saturation certificates
under `experiments/` and Lean-formalized non-hyperuniformity in `Laminate3DGeneric/`, see below).
See `notes/laminate3d.md`.

**Closer to the threshold: `a ↦ aaab, b ↦ ab`** (`Laminate3DQ2/`, `Q2.lam3D_not_hyperuniform`).
Here `λ₂ = 2 - √2 ≈ 0.586`, just above `λ₁^{-1/2} ≈ 0.541`, and the vertical variance is only
`≈ R^{3.13}`, so the `O(ρ^{3/2})` in-plane rate is too weak. The in-plane errors are instead
controlled by a formalized **Kendall bound** (below), which gives `O(R³)` in total. The window
identity becomes `λ₂^K λ₁^{2K} ((4+2√2) λ₁^K + √2)`, again with all bias modes cancelling.

## Extension: Kendall's Bound — Linear Variance of the Periodic Laminate

`kendall_crystal` (`TorquatoStillinger/Kendall/`). For a rectangular crystal `bs + T₁ℤ × T₂ℤ`,
the mean-square deviation of the disk count over a period cell is at most `C ρ`. The proof chain is:

* second-derivative van der Corput, giving the disk Fourier decay
  `|χ̂_ρ(ξ)| ≤ (4/π)√(ρ/‖ξ‖_∞)/‖ξ‖_∞` where `‖ξ‖_∞ = max(|ξ₁|, |ξ₂|)` (`chiC_bound`, `double_C_bound`);
* unfolding of the periodic sum;
* the coefficient formula;
* Parseval on `UnitAddTorus (Fin 2)` (Mathlib), together with `Σ_{n≠0} ‖n‖^{-3} < ∞`.

Two consequences follow. `crystal_boxVar` transfers the bound to box averages. With
`sigma7_eq_lattice` (the periodic `(AB)^ℤ` Σ7 laminate is a 30-point rectangular crystal) this gives
`plane_kendall`: `σ²(ρ) ≤ C ρ` for the periodic laminate, improving the earlier `O(ρ^{3/2})`.

## Extension: The Large Sieve — Horizontal Parts for Arbitrary Stackings

A second method combines a Fourier series in the periodic direction with Plancherel plus a
**large sieve** in the aperiodic direction (`Kendall/LargeSieve.lean`, `HorizLS.lean`, `Ball3.lean`,
`Horiz3.lean`; notes in `notes/large_sieve.md`). It controls the horizontal part for *every*
separated stacking:

* 2D (`horiz_crystal`): rows that are 1D lattices with arbitrary offsets and separated heights.
  The count minus its `x`-average has mean square `O(R)`, improving our earlier elementary van der
  Corput `O(R^{3/2})` bound in `Pisot/Horizontal.lean` to optimal `O(R)` for arbitrary `ω`.
* 3D (`horiz3_torus`): copies of a planar crystal stacked at arbitrary separated heights.
  The in-plane error has mean square `O(R²)`.
* Analytic inputs:
  * a discrete large sieve (`large_sieve`, via a Fejér square);
  * the Fourier decay of the 3D ball `|B̂_R(K)| ≤ R/(π|K|²) + 1/(2π²|K|³)` (`ball3_ft_bound`,
    proved by rotation invariance with a Householder reflection);
  * `ℤ³` lattice sums via `ZLattice.summable_norm_rpow`.

Consequently, for these laminates hyperuniformity is decided by the **vertical** (1D) part alone.

**A hyperuniform 3D laminate** (`Laminate3DTM/`, `TM3.lam3D_TM_hyperuniform`). Copies of the
periodic Σ7 laminate are stacked at the Thue–Morse heights `blockBaseY omegaTM n`. The resulting
point set satisfies `σ²(R) = O(R²) = o(R³)`. The proof combines:

* the 3D horizontal bound above;
* an exact vertical estimate (`vert_TM`). Thue–Morse pairing makes the even planes a lattice
  `kλ`; a midpoint rule then shows that the parabolic kernel `(R² − t²)₊` sums to its mean up to
  `O(R)`, and the TM sign modulation cancels in pairs.

**General criterion** (`Laminate3DGen/`, namespace `Gen3`). For *any* separated stacking `S` of
periodic Σ7 planes (gaps between 1 and `G`), `boxVar3_le` gives `σ² ≤ 2V² + C R²`, where `V`
bounds the vertical part. Hence `isHyperuniform3_of_vertical`: the laminate is hyperuniform as
soon as the vertical part is `o(R^{3/2})`. The Thue–Morse result is re-derived as an instance
(`lam3D_TM_hyperuniform'`).

**Second-order discrepancy suffices** (`VertGen.lean`, `vert_gen`). If the heights are
`Y n = α n + e n` with `e` bounded and window sums of `e − ē` growing like `log ℓ`, then the
vertical part is `O(R log R)`. Hence the **3D Fibonacci laminate is hyperuniform**
(`FibInstance.lean`, `fib3D_hyperuniform`, `λ₂ = −1/φ`). The proof reuses the existing Fibonacci
facts `SF_bounded` and `SF_window_log` via the identity `h(x) = α + β ψ_F(x)`.

Together with `lam3D_not_hyperuniform` (`a⁵b/ab`) and `Q2.lam3D_not_hyperuniform` (`aaab/ab`), both
sides of the conjectured three-dimensional threshold `|λ₂| < λ₁^{-1/2}` now have formalized
examples.

**Generic-block 3D `a⁵b/ab` non-hyperuniformity & 3D Σ7-twist FCC specialization** (`Laminate3DGeneric/`, namespace `Generic3D`, 6 modules, 2,806 lines). Generalizes `Laminate3D/` to arbitrary block heights `ℓ_a, ℓ_b > 0`, arbitrary finite lists of internal plane elevations `0 ≤ τ < ℓ_x` (allowing multiple orbits at identical height), arbitrary per-plane horizontal shifts `s_{x,r} ∈ ℝ²`, and arbitrary 2D rectangular crystals `bs + T₁ℤ × T₂ℤ`. Using an exact four-term cancellation of the cubic and quadratic moments (`Generic3D.window_diff_generic_formula`), exact polynomial closed forms in `ℚ(√5)[ℓ, m₀, m₁][X, Y]` (`Generic3D.len_mom_closed`, `Generic3D.window_diff_generic`, generated by `scripts/gen/gen_generic3d.py`), and a shift-uniform Kendall bound (`Generic3D.shifted_crystal_bound_lin`), `Generic3D.generic3D_not_hyperuniform` proves `¬ IsHyperuniform3 (lam3D C)` whenever `ℓ_a m_b ≠ ℓ_b m_a`. Specializing to the 2D Σ7 CSL hexagonal lattice (`bs = {(0,0), (√7/2, √21/2)}`, `T₁ = √7`, `T₂ = √21`, covolume `7√3/2`; `Generic3D.sigma7CSL_latInj`, `Generic3D.sigma7CSL_covolume`) with `m_a = 56`, `m_b = 63`, and the one-sided bounds `ℓ_a ≥ 6.82`, `ℓ_b ≤ 7.65` (implied by the Krawczyk-certified height intervals `ℓ_a ∈ [6.82, 6.83]`, `ℓ_b ∈ [7.64, 7.65]`, giving `ℓ_a m_b - ℓ_b m_a ≥ 1.26 > 0`) yields `Generic3D.sigma7Twist3D_not_hyperuniform` and `Generic3D.sigma7Twist3D_csl_not_hyperuniform` (while the 3D Σ7-twist FCC geometric existence, non-overlap, saturation, and in-plane CSL-periodic jamming certificates are `[CA]+[Math]` under `experiments/`, not formalized in Lean 4).

---

## Extension: Hyperuniformity Is Not a Local Property

`local_indistinguishability` (`Pisot/Local.lean`, with `Pisot/Periodic.lean`). For every radius `ρ`
there is a `ρ`-dependent **periodic** slab order `ω₁` such that `Sigma7Packing ω₁` and the
non-Pisot packing `Sigma7Packing omegaSub`:

* are both infinite, non-overlapping, uniformly saturated and strictly jammed;
* have the same *set* (support) of `ρ`-patches, since every `ρ`-box patch of either one occurs as
  an exact translate in the other;
* differ in hyperuniformity: `ω₁` is hyperuniform (`periodic_laminate_hyperuniform`, any period) and
  `omegaSub` is not.

Hence any bounded-radius notion of "defect-free" that depends solely on patch support (ignoring
patch frequencies) and admits all periodic `Σ7` polytypes (or even the `ρ`-dependent long-period
polytypes `Sigma7Packing ω₁`) must also admit the non-hyperuniform packing `Sigma7Packing omegaSub`
(whereas local rules forbidding grain boundaries or specific local arrangements such as adjacent
`BB` slabs, or criteria sensitive to patch frequencies, are unconstrained by this theorem). See
`notes/defect_hierarchy.md` and Section 4.4 of `paper/main.pdf`.

---

## Repository Layout

```text
.
├── TorquatoStillinger/         # 102 modules, 41,292 lines total
│   ├── Defs.lean … Main.lean, StrongJamming.lean, PeriodicJamming.lean, StationaryBernoulli.lean
│   │                           # 11 files, 14,425 lines — core 2D disproof (Σ7 packing, saturation, stress,
│   │                           #     global/torus/decaying jamming, Ω(R⁴)/Ω(R³), stationary Bernoulli) & strong-jamming obstruction
│   ├── NonPisot/               # 13 files, 4,230 lines — non-Pisot counterexample, repetitivity, O(M^{β-1}) Banach density
│   │   ├── Substitution, Supertile, Occurrences, CountBounds, RowCount, BlockReduce
│   │   ├── Constants, CertBase, Certificates          # rational certificates at R = 60
│   │   ├── Main                                       # disproof_nonPisot_substitution
│   │   └── Repetitive, PackingRepetitive, BanachDensity # linear/Delone repetitivity, O(M^{β-1}) uniform Banach density
│   ├── Pisot/                  # 33 files, 8,822 lines — hyperuniformity criterion, critical case & exact orders
│   │   ├── Sawtooth, VdC, HorizInt, Rows, Horizontal  # horizontal part: mean E² ≤ 8000 R^{3/2}
│   │   ├── Chord, ChordCalc, Vertical, Abel, VerticalMain, Criterion, Reduction
│   │   │                                              # vertical part, (B)+(U) ⇒ hyperuniform
│   │   ├── Instances, Periodic, FibSubst, FibTwoSided # periodic, Thue–Morse, Fibonacci (|λ₂| < 1)
│   │   ├── Local                                      # hyperuniformity is not a local property
│   │   ├── PeriodDoubling, ProfileTools, PDGap, PDBound, PDVariance, PDFinal, PDMain
│   │   │                                              # |λ₂| = 1: period doubling not hyperuniform
│   │   ├── VarUpper, NonPisotOrder, PDOrder           # variance upper bounds; non-Pisot exact order
│   │   ├── BVRiemann, PDSharp, PDSharpMain            # period doubling σ² ≍ R² (no logarithm)
│   │   └── PisotRate, FibRate, PisotRateLog           # |λ₂| < 1 rates: O(R^{3/2}), Fibonacci O(R^{3/2} log² R)
│   ├── Laminate3D/             # 10 files, 2,139 lines — 3D Pisot laminate a⁵b/ab not hyperuniform
│   │                           #     (Subst, Closed, Window, Kernel, FixedPoint, Vertical, Planes, Model, Main, PlaneKendall)
│   ├── Laminate3DQ2/           # 7 files, 1,414 lines — 3D aaab/ab not hyperuniform (uses Kendall), namespace Q2
│   ├── Laminate3DTM/           # 4 files, 1,558 lines — 3D Thue–Morse stacking IS hyperuniform (large sieve), namespace TM3
│   ├── Laminate3DGen/          # 6 files, 1,583 lines — 3D any separated stacking: hyperuniform iff vertical part small
│   ├── Laminate3DGeneric/      # 6 files, 2,806 lines — generic-block 3D a⁵b/ab non-HU & Σ7-twist FCC specialization (Generic3D)
│   └── Kendall/                # 12 files, 4,315 lines — Kendall's O(ρ) bound & large sieve
│                               #     (VdCGen, DiskFT, Slices, Unfold, Crystal, Coeff, Parseval, Box, LargeSieve, HorizLS, Ball3, Horiz3)
├── TorquatoStillinger.lean     # root library export
├── Challenge.lean              # Palomar audited statement surface (3 theorems, Mathlib-only)
├── Solution.lean               # Palomar proved solution matching Challenge.lean
├── Audit.lean                  # #print axioms audit (168 declarations)
├── comparator.json             # Palomar Comparator configuration
├── formalization.yaml          # Palomar metadata (v0.4)
├── paper/                      # Companion LaTeX manuscript & compiled PDF
│   ├── main.tex                # Main manuscript entry point
│   ├── sections/               # 8 modular sections & appendices (01_intro .. 08_appendix_3d_proof)
│   ├── references.bib          # Bibliography
│   └── main.pdf                # Compiled manuscript PDF
├── proof.md                    # consolidated mathematical & formalization summary
├── scripts/verify.sh           # low-memory sequential build, hygiene & axiom check
├── scripts/verify_paper_lean_refs.py # static Lean–TeX cross-reference & ledger checker
├── scripts/gen/                # generators for the 3D closed-form certificates
├── notes/                      # paper-style proofs and historical work log (notes/WORKLOG.md)
├── experiments/                # numerical checks and 3D computer-assisted certificates (Python)
├── CITATION.cff, .zenodo.json  # citation & Zenodo archival metadata
├── lakefile.toml, lake-manifest.json, lean-toolchain   # Lean 4 v4.36.0, Mathlib, -M 7168
└── LICENSE
```

---

## Reproducible Verification

> **Memory note:** `lakefile.toml` sets `moreLeanArgs = ["-M", "7168", "-j", "2"]`. On memory-constrained machines (e.g. 15 GB RAM / WSL2), avoid unbounded parallel full builds and instead build **one module at a time** in dependency order using the provided script:

```bash
bash scripts/verify.sh
```

Or check individual modules and the axiom audit manually:

```bash
lake --old build TorquatoStillinger.Main
lake --old env lean -M 7168 -j 2 Audit.lean
```

All 168 declarations in [`Audit.lean`](Audit.lean) print solely:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Palomar submission layout

This repository is laid out as a [Palomar](https://palomar-registry.org) submission:

- `Challenge.lean`: the audited statement surface (namespace `TorquatoStillinger.Challenge`). It imports Mathlib only, copies the core definitions verbatim, and states three theorems with `sorry`:
  - `TorquatoStillinger.Challenge.exists_strictlyJammed_saturated_not_hyperuniform`
  - `TorquatoStillinger.Challenge.original_torquato_stillinger_conjecture_false`
  - `TorquatoStillinger.Challenge.not_isGloballyStrictlyJammedStrong_of_isSaturated`: no saturated packing satisfies the variant of global jamming that also forces the bounded microscopic field to be constant. This is why the definition constrains only the macroscopic strain.
- `Solution.lean`: reproduces `Challenge.lean`'s public imports and public definitions verbatim (ensuring identical kernel elaboration under `lake comparator`) and proves all three compared theorems using private imports from `TorquatoStillinger/` (`Main`, `StrongJamming`, and `NonPisot.BanachDensity`).
- `comparator.json`: Comparator configuration. Permitted axioms: `propext`, `Quot.sound`, `Classical.choice`.
- `formalization.yaml`: metadata (v0.4), including the AI-automation disclosure.

All Lean sources use the module system (`module` / `public import` / `@[expose] public section`).

Not part of the compared statements (`Challenge.lean` / `comparator.json`):
- the explicit quantitative values `ρ̄_sub ≈ 1.0442`, `O(M^{β-1})` Banach density rate, and `σ²(R_j) ≍ R_j^{2+2β}` variance order (formalized in `NonPisot/`, audited in `Audit.lean`);
- finite-periodic torus DTSC strict jamming, the `ω_run` (`Ω(R⁴)`) and stationary bi-infinite Bernoulli (`StationaryBernoulli.lean`, `Ω(R³)`) counterexamples, 2D Pisot/critical regime witnesses, local indistinguishability, Kendall's bound, the discrete large sieve, and all 3D laminate results including `Laminate3DGeneric/` (all formalized in `TorquatoStillinger/` and covered in the 168-declaration audit list `Audit.lean`);
- the computer-assisted 3D `Σ7`-twist FCC geometric existence/jamming/saturation certificates under `experiments/` (outward-rounded Python interval arithmetic, not formalized in Lean 4) and heuristic conjectures in `paper/main.pdf`.

---

## Authorship & AI Transparency Statement

**Zhaoting Ye** (Independent Researcher, ORCID [`0009-0006-8457-0482`](https://orcid.org/0009-0006-8457-0482)) is the sole author of this work and bears full responsibility for problem selection, strategic direction, and all scientific claims. In full transparency (matching `formalization.yaml` v0.4, `.zenodo.json`, and Section 6.2 of [`paper/main.pdf`](paper/main.pdf)), AI coding agents (**Claude Opus 5.5** via Claude Code and **Gemini 4 Neon** via Google Antigravity) wrote the Lean 4 definitions, statements, and proofs, carried out the supporting Python numerical and interval-arithmetic scripts, and drafted the companion manuscript under the author's direction and review. Mathematical validity of all formalized theorems rests independently on Lean 4's pure type-checking kernel (zero `sorry`, zero `native_decide`, zero custom axioms, standard axioms `[propext, Classical.choice, Quot.sound]` only), verified via Palomar Comparator (`Challenge.lean`/`Solution.lean`) and `Audit.lean`.
