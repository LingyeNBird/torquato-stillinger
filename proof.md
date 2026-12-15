# Draft paper: Strictly jammed, saturated, non-hyperuniform packings

> **Purpose of this file.** This is a complete but informal draft of the paper, written in Markdown
> so that no idea is lost. It is meant as source material for the final TeX paper (to be written
> separately). It records every result, every proof idea, the exact status of each claim, and the
> lessons and loose ideas gathered during the work.
>
> **Status labels used throughout.**
>
> | label | meaning |
> |---|---|
> | **[Lean]** | proved in Lean 4 + Mathlib; zero `sorry`; axioms only `propext`, `Classical.choice`, `Quot.sound` |
> | **[CA]** | computer-assisted proof: rigorous interval arithmetic (mpmath `iv`) or exact computer algebra (sympy) plus a paper argument; not in Lean |
> | **[Num]** | numerical evidence only |
> | **[Heur]** | heuristic or conjectural |
>
> Repository map: core 2D disproof in `TorquatoStillinger/{Defs,Geometry,Packing,Saturation,Stress,Jamming,PeriodicJamming,NonHyperuniform,Main,StrongJamming,StationaryBernoulli}.lean`.
> Extensions are in `NonPisot/`, `Pisot/`, `Kendall/`, and `Laminate3D*/`.
> Palomar statement surface: `Challenge.lean` / `Solution.lean`. Supporting notes are in `notes/*.md`; computations are in `experiments/`.

---

## Title (working)

*Strictly jammed saturated packings need not be hyperuniform: a formal disproof of the
Torquato–Stillinger conjecture, a sharp criterion for substitution laminates, and the
three-dimensional picture*

## Abstract (draft)

Torquato and Stillinger (2003) postulated that every strictly jammed, saturated, infinite packing of
identical spheres is hyperuniform. We construct explicit packings of identical disks in the plane that
are infinite, uniformly saturated and strictly jammed, yet not hyperuniform. They are made of
triangular-lattice slabs of two thicknesses joined along Σ7 coincidence-site-lattice twin
boundaries. Strict jamming holds locally (no rattlers), collectively, globally against
non-volume-increasing linear strains and uniformly bounded microscopic rearrangements, in the exact
finite-periodic 2-torus Donev–Torquato–Stillinger–Connelly sense for every periodic member, and
against horizontally periodic, vertically decaying displacements for every infinite member.

For a deterministic slab order the number variance in disks of radius R grows like R⁴. A random
i.i.d. slab ensemble (including a single stationary bi-infinite point process via Palm inversion) has
variance ≳ R³. Our primary *repetitive* (linearly repetitive, Delone-repetitive, uniform Banach
density) counterexample comes from a non-Pisot substitution. All of these results are formalized in
Lean 4 with Mathlib.

For laminates ordered by a two-letter substitution we prove a `(B)+(U)` hyperuniformity criterion in
dimension 2 and verify all three spectral regimes (`|λ₂| < 1` hyperuniform for periodic, Thue–Morse,
and Fibonacci; critical `|λ₂| = 1` non-hyperuniform `σ² ≍ R²` for period doubling; `|λ₂| > 1`
non-hyperuniform `σ² ≍ R^{2+2β}` for `abbbb/a`), formulating the general non-degenerate dichotomy as
a conjecture (noting `a ↦ aba, b ↦ bab` has `λ₂ = 1` yet yields periodic hyperuniform `(ab)^ℤ`). We
also show local indistinguishability: for every radius ρ there is a ρ-dependent periodic
(hyperuniform) Σ7 polytype sharing the exact same *set* (support) of ρ-patches as `X_sub`, so any
bounded-radius "defect-free" notion depending only on patch support that admits all periodic Σ7
polytypes must also admit `X_sub`.

In dimension 3:
- We formalize hyperuniformity and non-hyperuniformity results for stacked planar laminates. These
  support a dimension-dependent threshold |λ₂| < λ₁^{1−d/2}.
- We construct, with a computer-assisted proof (`[CA]+[Math]`), saturated sphere packings built
  from Σ7 *twist* grain boundaries in FCC that are strictly jammed against in-plane CSL-periodic,
  vertically decaying (or z-periodic) displacements.
- We prove in Lean 4 (`Laminate3DGeneric/`, `[Lean]`) that generic-block a⁵b/ab-ordered stackings
  (specialized directly to the 2D Σ7 CSL lattice and the certified Σ7-twist FCC block parameters)
  are not hyperuniform.

---

## 1. Introduction

### 1.1 Hyperuniformity and jamming
- **Hyperuniformity.** A point pattern is hyperuniform if its number variance σ²(R) in a spherical
  window of radius R grows more slowly than the window volume, equivalently S(k) → 0 as k → 0.
  Background: Torquato–Stillinger 2003, and the reviews by Torquato (2018, Phys. Rep.; 2018, J. Chem. Phys.).
- **Jamming hierarchy** (Torquato–Stillinger 2001; Donev–Torquato–Stillinger–Connelly 2004;
  Torquato–Stillinger 2010 RMP), defined for finite systems with hard-wall or periodic boundaries:
  - **local:** each particle is trapped by its neighbours;
  - **collective:** no subset can move;
  - **strict:** additionally, no volume-nonincreasing deformation of the boundary is possible.
- **Infinite packings.** Donev et al. remark that infinite packings are "mathematically delicate".
  No standard formal definition for infinite packings was found in the cited surveys.

### 1.2 The conjecture and its history
- **2003** (Torquato–Stillinger, PRE 68, 041113, Sec. V.1, verbatim): "An attractive postulate
  would be that all strictly jammed saturated infinite packings of identical spheres are
  hyperuniform."
  - No dimension restriction is stated.
  - Named examples include the triangular lattice in 2D and FCC in 3D.
  - Hyperuniformity is defined there by σ²(R) ~ R^{d−1} (surface-area scaling). Both an ensemble
    average and a single-realization volume average are discussed.
- **2010** (RMP review): restated as a conjecture "all strictly jammed saturated packings of
  congruent spheres (disordered or not) are hyperuniform".
- **2018 reviews:** "there is no rigorously known counterexample to this conjecture".
- **2021** (Torquato, PRE 103, 052126):
  - proposes a refined variant, "Any strictly jammed infinite packing of identical spheres that is
    defect-free is hyperuniform";
  - the stated reason is that "the saturation property may not exclude dislocations in strictly
    jammed crystal states";
  - "defect-free" is not defined mathematically, and no counterexample to the original is given.
- **Related work:**
  - Godfrey–Moore (Phys. Rev. Lett. 121, 075503, 2018; arXiv:1804.04927) give a general
    statistical-mechanical argument linking nonvanishing configurational complexity of amorphous
    hard-sphere packings to non-hyperuniformity, illustrated explicitly on an exactly solvable
    quasi-1D narrow-channel hard-disk model; this is a physical argument rather than a rigorous
    proof for infinite packings in ℝ^d.
  - MRJ numerics: Atkinson et al. (PRE 94, 012902, 2016); arXiv:2311.06970, 2412.10883.
  - 1D substitution tilings:
    - Oğuz–Socolar–Steinhardt–Torquato (Acta Crystallogr. A 75, 3–13, 2019; arXiv:1806.10641):
      scaling threshold |λ₂| < √λ₁;
    - Roca González (arXiv:2310.20517): rigorous sufficient condition |μ| < λ^{d/2} for d ∈ {1, 2}.

    Neither treats layered or jammed packings.

**Remark for the paper.** Our 2D counterexample exploits exactly the mechanism anticipated in 2021:
planar defects (twin boundaries) compatible with saturation and strict jamming. In light of
Torquato's 2018 reviews and 2021 article reporting no known rigorous counterexample, this provides
an explicit machine-checked disproof of the original postulate (without claiming an exhaustive
literature search beyond those cited surveys).

### 1.3 Contributions (numbered for the paper)
1. **[Lean]** Explicit 2D counterexamples to the original conjecture:
   - primary linearly repetitive, Delone-repetitive non-Pisot witness (`omegaSub`) with uniform
     Banach density `ρ̄_sub ≈ 1.0442` at rate `O(M^{β-1})` and `σ²(R_j) ≍ R_j^{2+2β}`, `β ≈ 0.4738`;
   - deterministic warmup (`ω_run`) with centered-box density `≈ 1.0398` and `σ² ≥ R⁴/10⁵` (`R ≥ 4000`);
   - random Bernoulli ensemble (finite-window and single stationary bi-infinite point process via
     Palm inversion) with `Var ≥ R³/1000` (`R ≥ 10⁸`).
2. **[Lean]** Justification and robustness of infinite-packing jamming: the "strong" global jamming
   (bounded `u` forced constant) fails for every saturated set, while every periodic `Σ7` packing
   is finite-periodic torus DTSC strictly jammed and every infinite `Σ7` packing is horizontally
   `M₀L`-periodic, vertically decaying strictly jammed.
3. **[Lean]+[Heur]** 2D Σ7 substitution regimes: `(B)+(U)` criterion and formalized witnesses in all
   three regimes (periodic, Thue–Morse, Fibonacci; critical period doubling `σ² ≍ R²`; non-Pisot
   `abbbb/a`), with the general non-degenerate dichotomy formulated as Conjecture 4.5 (`[Heur]`).
4. **[Lean]** Locality obstruction: any bounded-radius "defect-free" notion depending solely on
   patch support (ignoring patch frequencies) that admits all periodic `Σ7` polytypes (or the
   `ρ`-dependent long-period polytypes `X₁`) must also admit `X_sub`. Within the family there is a
   positive result for the global condition `(B)+(U)`.
5. **[Lean]** Analytic tools:
   - Kendall's O(ρ) bound for planar crystals;
   - a discrete large sieve giving O(R) (2D) and O(R²) (3D) horizontal parts for arbitrary
     separated stackings.
6. **[Lean]** 3D planar laminates: a general criterion (vertical part o(R^{3/2}) ⇒ hyperuniform);
   Thue–Morse and Fibonacci are hyperuniform; a⁵b/ab and aaab/ab are not.
7. **[CA]+[Math]+[Lean]** 3D: Σ7-twist FCC block laminates. Exact existence, non-overlap, saturation,
   and in-plane CSL-periodic, vertically decaying (and z-periodic) strict jamming are certified
   for every block sequence with slab thickness ≥ 3 (`[CA]+[Math]`), while non-hyperuniformity of
   the generic-block `a⁵b/ab` stacking (specialized to the 2D `Σ7` CSL lattice and certified block
   parameters) is proved in Lean 4 (`Laminate3DGeneric/`, `[Lean]`).
8. **[Heur]+[Num]** Dimension-uniform law σ²_vert ~ R^{2(d−1)+2β}, giving the threshold
   β < 1 − d/2, checked numerically for d = 3, 4, 5.

---

## 2. Definitions (as formalized)

All of the following is in `TorquatoStillinger/Defs.lean`, `NonHyperuniform.lean`,
`StrongJamming.lean`, `PeriodicJamming.lean`, and `NonPisot/BanachDensity.lean`, copied verbatim
into `Challenge.lean`.

- **Points.** Vec2 = ℝ × ℝ, with distSq(u, v) = (u₁−v₁)² + (u₂−v₂)². Centres form X ⊆ Vec2, and
  spheres have unit diameter.
- **Packing:** p ≠ q ∈ X ⇒ distSq(p, q) ≥ 1.
- **Saturated:** ∀x ∃p ∈ X with distSq(x, p) < 1.
  **Uniformly saturated:** ∃ρ < 1 with ∀x ∃p, distSq(x, p) ≤ ρ.
- **Contact:** p, q ∈ X with distSq = 1.
  **Infinitesimal flex v:** ⟨q − p, v(q) − v(p)⟩ ≥ 0 for every contact.
- **Locally jammed:** for each p, the only w with ⟨p − q, w⟩ ≥ 0 for all contacts q is w = 0.
  So no rattlers.
- **Collectively jammed:** every flex supported on a finite set F vanishes.
- **Globally strictly jammed:** for every 2×2 matrix A with tr A ≤ 0, every bounded u
  (normSq(u(p)) ≤ M on X) and every flex v(p) = Ap + u(p), A is skew-symmetric.
- **Strictly jammed** = local ∧ collective ∧ global.
- **Horizontally periodic, vertically decaying strict jamming** (`IsDecayingStrictlyJammed X T₁`):
  every flex `A p + u(p)` with `tr A ≤ 0`, horizontally `T₁`-periodic `u`, and `u(p) → 0` as
  `|p.2| → ∞` forces both `A + Aᵀ = 0` and `u ≡ 0` on `X`.
- **Uniform Banach density** (`HasUniformBanachDensity X ρ`): density in `x + [-M, M]²` converges
  to `ρ` as `M → ∞` uniformly over all `x ∈ ℝ²`.
- **Delone repetitivity** (`IsDeloneRepetitive X`): every `R`-box patch reappears as an exact
  translate within bounded `L∞`-distance `ρ(R)` of every point of `ℝ²`.
- **Ball count and variance:**
  - N(x, R) = #(X ∩ closed disk(x, R));
  - boxSpatialVar(X, M, R, μ) = (2M)^{−2} ∫_{[−M,M]²} (N(x, R) − μ)² dx.
- **Hyperuniform (deterministic):** ∃μ: ℝ → ℝ such that ∀ε > 0, ∃R₀, ∀R ≥ R₀, ∀M₀, ∃M ≥ M₀ with
  boxSpatialVar ≤ εR².

### 2.1 Discussion of the definitions (for the paper; reviewers will ask)
- **Hyperuniformity.**
  - Our predicate is the modern o(R^d) condition, using a single-configuration volume average.
    This is weaker than the 2003 R^{d−1} condition.
  - Our counterexamples have σ² ≳ R⁴ (deterministic) or R^{2+2β} with β > 0 (repetitive), so
    they violate every standard version.
  - The ∃μ / ∃M quantifiers make "not hyperuniform" a *strong* statement: for every candidate
    mean and along all large boxes.
- **Strict jamming of infinite packings.**
  - The literature definitions are for finite or periodic systems.
  - Our global condition quantifies over all bounded microscopic fields and all trace-nonpositive
    strains, and concludes only that A is a rotation.
  - **[Lean] `not_isGloballyStrictlyJammedStrong_of_isSaturated`:** if one also demands that u be
    constant on X, no saturated packing qualifies. The reason is that lifting the half-plane above
    a centre (u = (0, 1) above, 0 below, A = 0) is a bounded flex: contacts across the line open
    and others are unchanged. So the strong variant is vacuous, and our definition is the natural
    strongest non-vacuous choice of this form.
  - Alternative (formalized in 2D in `PeriodicJamming.lean` and included in `Challenge.lean`; also
    used in 3D, §10.4): require `u` to be horizontally periodic and decay vertically at infinity
    (`IsDecayingStrictlyJammed`), forcing both `A + Aᵀ = 0` and `u ≡ 0`. Exact finite-periodic
    2-torus DTSC strict jamming (`IsPeriodicStrictlyJammed`) is also formalized in 2D for every
    periodic slab sequence (`sigma7_periodicStrictlyJammed`).
- **Rattlers.** There are none (local jamming), which agrees with the 2021 remark that the
  conjecture excludes packings with rattlers.
- **Dimension.** The postulate has no dimension restriction, and the 2003 paper itself uses 2D
  examples. A 2D counterexample therefore refutes it as stated. Mention that the physically most
  interesting case is d = 3 (§11).

---

## 3. The Σ7 twin-slab packings in the plane

### 3.1 Geometry (`Geometry.lean`)
- **Slabs.** Triangular lattice slabs of unit spacing, with horizontal period L = √7, which is the
  Σ7 coincidence-site-lattice period.
- **Blocks.** A block is a U-slab of H layers glued to its reflected D-slab across Σ7 symmetric
  tilt (twin) boundaries.

  | block | H | disks per period | height | density |
  |---|---|---|---|---|
  | A (ω_n = false) | 6 | 12 | h_A = √3(4 + 2√2)/√7 ≈ 4.470 | ρ_A = 12/(√3(4+2√2)) ≈ 1.0146 |
  | B (ω_n = true) | 9 | 18 | h_B = √3(7 + 2√2)/√7 ≈ 6.434 | ρ_B = 18/(√3(7+2√2)) ≈ 1.0574 |

- **Key design point.** Every (U, D) block returns to horizontal phase 0 mod L, so blocks stack
  seamlessly in *any* order ω: ℤ → Bool. Explicit site coordinates are given by `sitePos`.
- **Mechanism.** The densities differ, ρ_A ≠ ρ_B, because the boundary excess is the same per
  block while the bulk thickness differs. This density contrast is what breaks hyperuniformity
  when the order has large fluctuations.

### 3.2 Packing and saturation
- **[Lean] Packing** (`Packing.lean`): every bulk bond and both grain-boundary bonds c± have
  length exactly 1. All other distances are ≥ 1. The point set is infinite.
- **[Lean] Saturation** (`Saturation.lean`): every point is within squared distance 3/4 of a
  centre. The true covering radius² is ≈ 0.5736.

### 3.3 Self-stress (`Stress.lean`)
- **[Lean]** There is an explicit equilibrium self-stress w(e) ∈ ℚ(√2) on all contacts:
  - its weights lie in [1/2, 7√2/4];
  - force balance holds exactly at every site;
  - the stress is exactly isotropic per block cell:
    Σ_{e ∈ cell} w(e)⟨e, Ae⟩ = √3 · Area · tr(A).

### 3.4 Strict jamming (`Jamming.lean`)
- **Local:** a strictly positive stress plus linear independence of adjacent bonds rules out any
  admissible single-sphere motion.
- **Collective:** a finite-region work identity, using that a positive stress makes every
  contact's first-order change vanish, together with exact bar rigidity of the triangulated
  twin-slab network (`sigma7_barRigid`).
- **Global:**
  - The ingredients are the exact isotropic block stress, the finite-box work-boundary identity,
    and quantitative triangle and grain-boundary rigidity with discrete telescoping.
  - Boundary terms are O(perimeter) because u is bounded, while the bulk term is ∝ area·tr A.
  - So tr A = 0 and all contact rows vanish; rigidity then forces A to be skew.
- **[Lean] C¹ corollary:** any smooth hard-sphere deformation curve has a skew-symmetric strain
  derivative.

### 3.5 Non-hyperuniformity (`NonHyperuniform.lean`, `Main.lean`)
- **Deterministic order** ω_run(n) = [r² + r ≤ |n|] with r = ⌊√|n|⌋. This gives alternating pure
  A-runs [r², r²+r) and pure B-runs [r²+r, (r+1)²).
  - **[Lean]** centered-box density ρ̄ = 30/(L(h_A + h_B)) ≈ 1.0398;
  - **[Lean]** for all R ≥ 4000, every μ and all large M: boxSpatialVar ≥ R⁴/100000.

  Idea: inside long runs, windows of radius R sit in pure-A or pure-B regions with densities
  differing by Δρ, so N − μ ≈ Δρ·πR²/2 on a positive fraction of the box. Hence the variance is
  ≳ R⁴.
- **Random ensemble:**
  - i.i.d. uniform block types plus a uniform horizontal phase;
  - **[Lean]** every realization is a strictly jammed saturated packing, and the ensemble variance
    is ≥ R³/1000 for R ≥ 10⁸;
  - tools: the law of total variance, horizontal-phase chord averaging, single-flip sensitivity
    ≥ R/4, and the Boolean-cube variance bound.
- **[Lean] Headline theorems:**
  - `disproof_original_torquato_stillinger_deterministic`, `_euclidean` (transport to
    `EuclideanSpace ℝ (Fin 2)`), `_random`;
  - Palomar statements (`TorquatoStillinger.Challenge.*`):
    `TorquatoStillinger.Challenge.exists_strictlyJammed_saturated_not_hyperuniform`,
    `TorquatoStillinger.Challenge.original_torquato_stillinger_conjecture_false`.

---

## 4. A repetitive counterexample (non-Pisot substitution)

- **Order.** Fixed point of σ: a ↦ abbbb, b ↦ a, with λ₁,₂ = (1 ± √17)/2 and |λ₂| ≈ 1.56 > 1.
- **[Lean] `disproof_nonPisot_substitution`:** for even j ≥ 20, R_j = 60λ₁^j, every μ and all large
  M,

  boxSpatialVar ≥ (1/50000)(18 λ₂^j λ₁^j / L)².

  That is, σ² ≳ R^{2+2β} with β = ln|λ₂|/ln λ₁ ≈ 0.4738.
- **Proof architecture:**
  - **Constants:** the excess functional ψ is a left λ₂-eigenvector, and supertile excess is
    exactly λ₂^j ψ_x.
  - **Row counting:** |ballCount − Σ chord lengths| ≤ 18 per block.
  - **Reduction to the vertical sum:** Abel summation at word level, then rescaling.
  - **Certificates:** rational certificates (28- and 21-letter words, generated by script) at
    R = 60.
  - **Positive density of good windows:** bounded-gap occurrences (via `decide +kernel`) give a
    positive density of strips.
- **[Lean] Repetitivity & uniform Banach density:** the two-sided order is legal and linearly
  repetitive (every n-word occurs in every window of length 6250n); minimality and unique ergodicity
  follow by classical symbolic dynamics (Durand 2000; Lagarias–Pleasants 2003, `[Math]`, not
  formalized in Lean). The point set is Delone-repetitive (`omegaSub_packing_repetitive`,
  `omegaSub_isDeloneRepetitive`) and has uniform Banach density `ρ̄_sub ≈ 1.0442` at sharp rate
  `O(M^{β-1})` (`omegaSub_uniform_banach_density_rate`, `omegaSub_has_uniform_banach_density`).
- **[Lean] `disproof_nonPisot_repetitive` & `disproof_nonPisot_banach_repetitive`:** a single
  packing that is infinite, saturated, strictly jammed (including decaying-displacement), linearly
  and Delone repetitive, uniformly Banach dense, and not hyperuniform (the witness in `Solution.lean`).
- **[Lean] Exact order** (`nonPisot_variance_order`): σ²(R_j) ≍ (λ₁^j |λ₂|^j)².

---

## 5. Sharp criterion for 2D substitution laminates

- **Decomposition.** Write N − μ = A(x₂) + E(x).
  - A is the vertical part: row chords against the mean.
  - E is the horizontal part: the exact lattice-point sawtooth error.
- **[Lean] Horizontal bound** (`horizontal_bound`): for every order, the box average of E² is at
  most 8000 R^{3/2}. Tools:
  - the identity #row ∩ disk = 2w − s(u+w) + s(u−w);
  - the sawtooth correlation ∫ s(u+p) s(u+q) = B̃₂(p−q)/2;
  - the first-derivative van der Corput bound |∫κ(f)| ≤ 1/(16λ).
  - **Improved [Lean]:** O(R) for arbitrary separated stackings via the large sieve (§7).
- **[Lean] Vertical criterion:** under VertHyp (bounded ψ-discrepancy, bounded height discrepancy,
  uniform Cesàro means of W_n), the packing is hyperuniform.
  - **(B)+(U) form:** a bounded ψ-primitive with a uniform mean implies hyperuniform.
- **[Lean] Instances, hyperuniform:**
  - periodic (AB)^ℤ, and any period;
  - Thue–Morse (λ₂ = 0);
  - Fibonacci (λ₂ = −1/φ).
- **[Lean] Critical case |λ₂| = 1:** period doubling (a ↦ ab, b ↦ aa, λ₂ = −1) is **not**
  hyperuniform, although it is limit-periodic with pure point diffraction.
  - Proof: pair windows whose words differ in exactly one block, using Toeplitz shift invariance.
    This gives a vertical gap (ψ_b − ψ_a)G(z*) = Θ(R) up to O(√R log R).
  - Hence σ² ≥ cR² along R = 4^{N−2}.
  - Sharp order σ² ≍ R², with no logarithm (`PDSharp`, via the supertile recursion
    J_k = J_{k+1} − E_k).
- **Spectral regimes & non-degenerate conjecture:** All three regimes are witnessed in Lean by
  genuine substitutions (`abbbb/a`, period doubling, Fibonacci/Thue–Morse/periodic). Since
  `a ↦ aba, b ↦ bab` has `λ₂ = 1` yet produces the periodic hyperuniform sequence `(ab)^ℤ`, the
  general two-letter classification requires non-degeneracy hypotheses and is formulated as
  Conjecture 4.5 **[Heur]** in `paper/main.pdf`.
- **Exact variance orders [Lean]:**

  | regime | example | σ²(R) |
  |---|---|---|
  | \|λ₂\| > 1 | abbbb/a | ≍ R^{2+2β} |
  | \|λ₂\| = 1 | period doubling | ≍ R² |
  | \|λ₂\| < 1 | periodic, Thue–Morse | O(R^{3/2}) |
  | \|λ₂\| < 1 | Fibonacci | O(R^{3/2} log² R) |

  **[Num]** All three hyperuniform cases behave like σ² ≈ R. The exponent 3/2 is an artefact of
  the method; with the large sieve the horizontal part is O(R), and the remaining gap is in the
  vertical rate.
- **Dimension comparison.** The 1D point-set scaling threshold is |λ₂| < √λ₁, while the 2D laminate
  threshold is |λ₂| < 1 (for non-degenerate substitutions). Example: abbbb/a has
  `|λ₂| ≈ 1.5616 < √λ₁ ≈ 1.6005`, so it lies in the predicted hyperuniform regime as a 1D point set,
  yet the 2D laminate is provably not hyperuniform **[Lean]**.

---

## 6. The refined (2021) conjecture: what can and cannot be said

- **Tier 1:** strictly jammed + saturated does **not** imply hyperuniform **[Lean]**.
- **Tier 2:** strictly jammed (including decaying-displacement) + saturated + linearly/Delone
  repetitive + uniform Banach density does **not** imply hyperuniform **[Lean]**. (Minimality and
  unique ergodicity follow from linear repetitivity by classical symbolic dynamics **[Math]**.)
- **Tier 3:** **[Lean] `local_indistinguishability`.**
  - For every ρ there is a ρ-dependent periodic order ω₁ such that Σ7(ω₁) and Σ7(omegaSub) are both
    infinite, saturated, and strictly jammed and have identical *sets* (supports) of ρ-patches
    (mutual exact translates).
  - ω₁ is hyperuniform (any period) and omegaSub is not.
  - Construction: by linear repetitivity, all n-words of omegaSub appear in windows of length
    6250n. Choose q ≥ 6250n with ω[q, q+n) = ω[0, n) and set ω₁(z) = ω(z mod q).
  - Consequence: any bounded-radius "defect-free" notion depending solely on patch *support*
    (ignoring patch frequencies) that admits all periodic Σ7 polytypes (or the ρ-dependent
    long-period polytypes X₁) must also admit X_sub; local rules excluding grain boundaries or
    specific local arrangements such as adjacent BB slabs, or criteria sensitive to patch
    frequencies, are unconstrained by this theorem.
- **Tier 4 (positive, [Lean]):** within the Σ7 family, bounded displacement from a periodic
  structure (bounded ψ-primitive) plus a uniform mean implies hyperuniform. Candidate global
  definition of "defect-free": *bounded displacement from a periodic structure + unique ergodicity*.
- **Framing for the paper:**
  - We **do not** claim a refutation of the refined conjecture, since its key notion is undefined.
  - We present rigorous constraints on any formalization of it.
  - In the Palomar entry these results are deliberately not part of the compared statements.

---

## 7. Analytic tools (Lean)

### 7.1 Kendall's bound (`Kendall/`)
- **[Lean] `kendall_crystal`:** for a rectangular crystal bs + T₁ℤ × T₂ℤ, the mean-square deviation
  of the disk count over a period cell is ≤ Cρ.
- **Chain:**
  - the second-derivative van der Corput bound gives the disk Fourier decay
    `|χ̂_ρ(ξ)| ≤ (4/π)√(ρ/‖ξ‖_∞)/‖ξ‖_∞` where `‖ξ‖_∞ = max(|ξ₁|, |ξ₂|)` (`chiC_bound`, `double_C_bound`);
  - unfolding of the periodic sum;
  - the coefficient formula;
  - Parseval on `UnitAddTorus (Fin 2)`;
  - Σ_{n≠0} ‖n‖^{−3} < ∞.
- **Consequences:**
  - `crystal_boxVar` transfers the bound to box averages;
  - with `sigma7_eq_lattice` (the periodic `(AB)^ℤ` Σ7 laminate is a 30-point rectangular crystal),
    `plane_kendall` gives σ²(ρ) ≤ Cρ.

### 7.2 Large sieve (`LargeSieve`, `HorizLS`, `Ball3`, `Horiz3`)
- **[Lean] Discrete large sieve** (via a Fejér square):
  Σ_{t≤Q} ‖S(j₀ + t)‖² ≤ 8N(Q + 1 + P/δ).
- **2D** (`horiz_crystal`): rows that are 1D lattices with arbitrary offsets at separated heights
  have count minus x-average with mean square O(R), improving our earlier elementary van der Corput
  O(R^{3/2}) bound in `Pisot/Horizontal.lean` for arbitrary ω.
- **3D** (`horiz3_torus`): planar crystals stacked at arbitrary separated heights have in-plane
  error with mean square O(R²). Inputs:
  - the ball Fourier decay |B̂_R(K)| ≤ R/(π|K|²) + 1/(2π²|K|³), proved via rotation invariance
    with a Householder reflection in WithLp;
  - ℤ³ lattice sums via `ZLattice.summable_norm_rpow`.
- **Moral:** for laminates, hyperuniformity is decided by the 1D vertical part alone.

---

## 8. Three dimensions I: stacked planar laminates (Lean)

- **Model.** Copies of the periodic 2D Σ7 laminate used as planes (the coordinates are (height,
  in-plane)), stacked at heights Y_n. Neither jamming nor saturation is claimed for these.
- **[Lean] General criterion** (`Gen3.boxVar3_le`, `isHyperuniform3_of_vertical`). For any
  separated stacking (gaps in [1, G]):
  - σ² ≤ 2V² + C_h R², where V bounds the vertical part;
  - so the laminate is hyperuniform if V = o(R^{3/2}).
- **[Lean] Vertical tools:**
  - **Midpoint rule for the parabolic kernel G(t) = (R² − t²)₊:**
    |Σ_k G(kλ + c) − 4R³/(3λ)| ≤ 9Rλ.
  - **Thue–Morse pairing:** the even planes form a lattice, so `vert_TM` gives O(R).
  - **Second-order discrepancy** (`vert_gen`): Y_n = αn + e_n with e bounded and window sums of
    e − ē growing like log ℓ gives V = O(R log R).
- **[Lean] Instances:**
  - Thue–Morse is hyperuniform (`lam3D_TM_hyperuniform`, and again via `Gen3`);
  - Fibonacci is hyperuniform (`fib3D_hyperuniform`, using h(x) = α + βψ_F(x)).
- **[Lean] Non-hyperuniform Pisot laminates:**
  - **a⁵b/ab** (λ₂ = 3 − √5): along R = λ₁^K R₀, σ² ≳ λ₁^{4K}λ₂^{2K} = R^{4+2β} with
    4 + 2β ≈ 3.67 > 3.
    - Exact window identity: λ₂^K λ₁^{2K}((57 + 25√5)λ₁^K + 1 + √5).
    - Closed-form supertile moments come from generated `linear_combination` certificates.
  - **aaab/ab** (λ₂ = 2 − √2 ≈ 0.586, just above λ₁^{−1/2} ≈ 0.541): σ² ≈ R^{3.13}, which needs
    Kendall for the in-plane error.
    - Window identity: λ₂^K λ₁^{2K}((4 + 2√2)λ₁^K + √2).
- **Conclusion.** Whereas our formalized 2D Pisot witnesses (Thue–Morse, Fibonacci, and every 2D
  laminate satisfying `(B)+(U)`) are hyperuniform, in 3D even pure-point Pisot laminates can fail
  hyperuniformity: the criterion depends on the dimension. Both sides of the conjectured 3D
  threshold |λ₂| < λ₁^{−1/2} have formalized examples.

---

## 9. Dimension-uniform heuristic [Heur]+[Num]

- **Setup.** Let the block sequence have discrepancy D(N) = Σ(m − ρh) ~ N^β, with
  β = ln|λ₂|/ln λ₁. The vertical kernel in ℝ^d is G_d(t) = (R² − t²)₊^{(d−1)/2}. Abel summation
  gives V ~ R^β ∫|G_d′| ~ R^{d−1+β}.
- **Law:** σ²_vert ~ R^{max(2(d−1)+2β, d−1)}. With the horizontal part O(R^{d−1}) for separated
  stackings, under non-degeneracy hypotheses hyperuniform ⇔ β < 1 − d/2 ⇔ |λ₂| < λ₁^{1−d/2}.
  - This matches the 1D scaling threshold √λ₁ (for point sets the right analogue is d = 1: β < 1/2),
    the witnessed 2D threshold |λ₂| < 1, and the witnessed 3D threshold λ₁^{−1/2}.
- **[Num]** (`experiments/vert_d.py`, non-integer jittered radii and unequal tile lengths
  `(1, √2)` for Thue–Morse): fitted exponents of Var/R^d against the prediction
  `max(d − 2 + 2β, −1)`:

  | substitution | β | d = 3 (fit / pred.) | d = 4 (fit / pred.) | d = 5 (fit / pred.) |
  |---|---|---|---|---|
  | TM (`ab/ba`, `ℓ=(1,√2)`) | −∞ | −0.98 / −1.00 | −1.03 / −1.00 | −1.04 / −1.00 |
  | Fibonacci | −1.000 | −0.86 / −1.00 | +0.02 / 0.00 | +1.00 / +1.00 |
  | aaab/ab | −0.436 | +0.06 / +0.13 | +1.12 / +1.13 | +2.17 / +2.13 |
  | a⁵b/ab | −0.163 | +0.68 / +0.67 | +1.66 / +1.67 | +2.66 / +2.67 |
  | abbb/aab (non-Pisot) | +0.300 | +1.62 / +1.60 | +2.63 / +2.60 | +3.62 / +3.60 |

- **Consequences:**
  - Non-Pisot substitutions are non-hyperuniform in every d ≥ 2.
  - For nonsingular two-letter substitutions |λ₁λ₂| ≥ 1, so β ≥ −1. Hence for d ≥ 4 only
    degenerate cases are hyperuniform: λ₂ = 0 (Thue–Morse), or a deviation vector with no
    λ₂-component.
  - Fibonacci (β = −1) is exactly critical at d = 4 (logarithmic).
  - With k letters, β is the exponent of the largest eigenvalue on which m − ρh has a component.
- **Principle:** if dimension d admits a "gluable jammed interface unit" (§10), every substitution
  with β > 1 − d/2 yields saturated, strictly jammed, non-hyperuniform packings. Higher dimensions
  make non-hyperuniformity *easier*. Only the interface unit is dimension-specific.

---

## 10. Three dimensions II: strictly jammed Σ7-twist sphere packings [CA]

### 10.1 Construction
- **Grains.** FCC {111} triangular layers, with in-plane spacing 1 and layer step h = √(2/3)
  (ABC stacking).
  - G1: 3 layers, unrotated.
  - G2: n layers, rotated about z by θ with cos θ = 13/14. This is a **Σ7 twist boundary**.
- **Common in-plane cell.** The CSL cell b₁ = a₁ + 2a₂, b₂ = R₆₀b₁ (Gram matrix
  [[7, 3.5], [3.5, 7]]), with 7 spheres per layer.
- **What failed first** (record for the paper's "why not simpler" remark):
  - The raw twist bicrystal is unjammed. At the optimal shift the gap is
    √(1 − 1/21) ≈ 0.9759 > h, with only 3 cross contacts per interface. Interface spheres can
    lift, so they are local rattlers.
  - A plain prism product of the 2D Σ7 packing is unjammed (layers slide).
  - Barlow (twin) stackings have equal layer density, so they are hyperuniform and give no
    counterexample.
- **Fix.** Torquato–Jiao SLP compression (sequential LP) from a perturbed bicrystal (×1.04,
  noise 0.02). The 3-layer grain G1 *reconstructs*: its layers buckle by ≈ 0.1. G2 stays perfect
  FCC.

### 10.2 The interface unit
- **[Num→CA]** For (3, n), n = 3..7:
  - the state is strictly jammed with no rattlers;
  - the in-plane cell stays exactly the CSL cell (up to a global rotation);
  - excess volume per interface E = 0.8857146 (per cell of area 7√3/2), independent of n to 1e-9;
  - contacts = 171 + 42(n − 3);
  - block height H_n = 5.191190 + (n − 3)h, i.e. a fixed unit plus n perfect layers.
- **[CA] Exact existence** (`hiprec.py`, `certify.py`):
  - Gauss–Newton on all 171 contact equations converges quadratically to residual 1e-300, even
    though 171 > 126 unknowns.
  - The reason: G2 is an *exact* rotated FCC slab (it matches the template to 7e-300). Treating
    G2 as rigid gives a **square 66 × 66 system**: the G1 positions, the G2 translation and L₃,
    against the 66 non-G2-internal contacts.
  - A Krawczyk inclusion holds in a box of radius 1e-60, so a unique exact solution exists.
  - Insertion of exact FCC layers (step τ = ((Ra₁ + Ra₂)/3, h)) and gluing preserve all local
    geometry. Hence exact states exist for every (3, n) and every block sequence.
- **[CA] R1 (non-overlap):** every non-contact pair has d² − 1 ≥ 2.1e-6, checked by intervals on
  configurations containing every local environment.
  - Implementation lesson: enumerate periodic images in an LLL-reduced basis. Skewed cells
    otherwise miss images.

### 10.3 Strict jamming for every block sequence [CA]
- **R2: positive, layer-compatible, isotropic self-stress** on (3,5), with min y ≥ 0.999998.
  - Layer-compatible means the forces on layer 1→2 contacts equal those on the translated 2→3
    contacts, and the one-layer virial is isotropic.
  - Inserting copies of the middle layer (with their forces) gives stresses for every (3, n),
    n ≥ 5.
  - (3,3) is too thin for this, so the LP is infeasible there.
  - **Redundant rows** of the equality system are exact identities, which makes a rigorous
    interval solve on a basis possible:
    - layer-2 equilibrium: Σ(f_a − f_b)r_a = 0;
    - the virial identity Σ y r_a r_z = H × traction. Equilibrium makes the traction
      cut-independent, and an isotropic global virial makes the shear traction vanish.
- **R2b: joint stress over n ∈ {3, 4, 5}.**
  - The 66 contacts touching G1 correspond across block types, and their forces are made
    identical.
  - The system is 474 × 510 with rank 341. All 133 dropped rows are exact identities:
    - 120 duplicates;
    - 6 total-force identities;
    - 3 traction identities;
    - 4 rows from the virial-traction identity.
  - A 341 × 341 interval Krawczyk solve gives min y ≥ 0.998.
  - **Observation:** the stress is very heterogeneous (max/min ≈ 6·10⁶ at an LP vertex), so LPs
    need a scaled lower bound.
- **R3 (rigidity):**
  - The open interface piece (2 G2 layers + G1 + 2 G2 layers) has flex space exactly translations
    plus rotations about in-plane axes (dimension 5). Certified by a 148 × 148 regular interval
    submatrix.
  - The 3-layer FCC window is likewise rigid (64 × 64 certificate).
  - **Numerical insight:** the period "jump" of an open block is G_n = −2H_n·I₂, which is exactly
    the rotation term. So nothing but rigid motion propagates through a block.
- **Theorem (periodic):** for every finite sequence with n_k ≥ 3, the glued packing is exact,
  strictly jammed (DTSC, first order) and rattler-free.
  - **Proof:**
    1. A positive stress y > 0 with yᵀA′v = 0 gives A′v = 0.
    2. Every flex is locally a rotation or translation on each window.
    3. Overlapping windows force a single global motion d = c + wz with ε = −sym(wẑᵀ).
    4. z-periodicity forces w = 0.
- **R4 (saturation):** fractional-grid maximum plus half the cell diameter gives hole radius
  ≤ 0.784 < 1.

### 10.4 Infinite stackings (definition with decaying displacements)
- **Definition.** A first-order unjamming motion is a pair (ε, d) where:
  - ε is symmetric with tr ε ≤ 0;
  - d is in-plane periodic with d_i → 0 as |z_i| → ∞;
  - r·(d_j − d_i + εr) ≥ 0 for all contacts.

  The packing is strictly jammed if every such motion is trivial.
  - Remark: with merely bounded d, the half-space lift is a nontrivial motion for *every* packing.
    This is the 3D analogue of the Lean lemma in §2.1.
- **Theorem [CA].** Every bi-infinite sequence with n_k ≥ 3 (possibly unbounded) gives a
  saturated, strictly jammed packing in this sense.
  - **Window identity:** let W be blocks a..b. Then

    Σ_W y·(row·v) = B_{a,b}(d) + (Σ p_k) tr ε,

    where the block virials S_k = p_k I are exactly isotropic and |B| ≤ C′ max |d| near the cuts.
    Letting a → −∞ and b → ∞ gives tr ε = 0 and all rows zero. Rigidity then gives d = c + wz,
    and decay forces c = w = 0.
- **Caveats:**
  - Motions are in-plane periodic with the CSL cell. Strict jamming is always relative to a chosen
    periodicity; non-CSL-periodic finite-cluster collective jamming and general Bloch-wave motions
    are not treated in 3D.
  - Both conventions (bounded-`u` strain rigidity and horizontally periodic, vertically decaying
    rigidity, plus finite-periodic 2-torus DTSC strict jamming) are formalized in Lean 4 in 2D
    (`Jamming.lean` and `PeriodicJamming.lean`).

### 10.5 Non-hyperuniformity of the a⁵b/ab block stacking [Lean] (`TorquatoStillinger/Laminate3DGeneric/`)
- **Aligned windows for arbitrary block data** (`Generic3D.window_diff_generic_formula`, `Generic3D.window_diff_generic`):
  - R = (4L_a + L_b)/2, W₁ = [L_a + R, 2L_a + R], W₂ = W₁ + L_a, with L_x = |σ^K x|.
  - The kernel breakpoints are L_a, 2L_a, 3L_a, 5L_a + L_b, 6L_a + L_b, 7L_a + L_b. These are
    level-K supertile boundaries of σ^{K+2}(a). This is purely combinatorial, so it holds for any
    positive lengths.
  - Across the 7 active supertiles (`a,a,a,a,b,a,a`), BOTH the cubic moment μ_{3,K} AND the quadratic
    moment μ_{2,K} cancel identically (`Generic3D.window_diff_generic_formula`), reducing D_K to a
    4-term linear combination of μ_{0,K} and μ_{1,K}.
- **Exact identity** (`Generic3D.len_mom_closed`, `Generic3D.window_diff_generic`; generated by `scripts/gen/gen_generic3d.py` and independently cross-checked in `experiments/symbolic_window.py`):
  - The supertile moments μ_{0,K}, μ_{1,K} and lengths satisfy non-resonant linear recursions, solved
    as exact polynomials in X = λ₁^K, Y = λ₂^K over ℚ(√5)[ℓ, m₀, m₁] and checked inside Lean's kernel.
  - The window difference is

    D_K = C·X³Y + c₂₂X²Y² + c₂₁X²Y + c₁₃XY³ + c₁₂XY²,

    C = (17 + 8√5)/20 · (ℓ_a + (√5 − 2)ℓ_b)² · (ℓ_a m_b − ℓ_b m_a).

  - The X⁴ and X³ terms vanish identically. C depends only on the heights ℓ and plane counts m,
    not on internal plane positions. The factor (ℓ_a + (√5 − 2)ℓ_b) is the pairing with the PF
    eigen-direction.
  - Cross-check: matches direct numerics to 1e-13. For the Σ7 blocks a = (3,5), b = (3,6)
    (m = 56, 63 sphere orbits per CSL cell), C = 265.617.
- **Vertical lower bound** (`Generic3D.vert_box_lower_generic`):
  - every level-(K+3) supertile begins with σ^K(σ²a);
  - Cauchy–Schwarz on the two windows gives ⟨V²⟩ ≳ D_K²/(L_a · max L_{K+3}) ≍ R^{4+2β};
  - hence 4 + 2β ≈ 3.67.
- **Horizontal part** (`Generic3D.shifted_crystal_bound_lin`, `Generic3D.boxVar3_lower_generic`):
  - each sphere orbit is a translate of the CSL lattice inside one plane, so the shift-uniform
    per-plane Kendall bound applies;
  - the number of active planes per unit height is uniformly bounded, giving total horizontal error O(R³).
- **Theorem [Lean]** (`Generic3D.generic3D_not_hyperuniform`, `Generic3D.sigma7Twist3D_not_hyperuniform`, `Generic3D.sigma7Twist3D_csl_not_hyperuniform`):
  If ℓ_a m_b ≠ ℓ_b m_a, the a⁵b/ab stacking is not hyperuniform.
  - The Σ7 CSL hexagonal lattice is represented explicitly as `{(0,0), (√7/2, √21/2)} + √7ℤ × √21ℤ`
    (`Generic3D.sigma7CSL_latInj`, `Generic3D.sigma7CSL_covolume`), and on the Krawczyk-certified height
    intervals ℓ_a ∈ [6.82, 6.83], ℓ_b ∈ [7.64, 7.65] with m_a = 56, m_b = 63, we have ℓ_a m_b − ℓ_b m_a ≥ 1.26 > 0.
  - Combined with §10.3–10.4 ([CA]): a saturated, CSL-periodically strictly jammed, non-hyperuniform sphere packing in ℝ³.
- **[Num] confirmation:** with blocks (3,5), (3,6), Var_vert/R³ takes the values 0.085, 0.062,
  0.25, 0.41, 0.64 at R = 10..1000. The TM, Fibonacci and periodic controls decay to 0.

---

## 11. Formalization

- **Setup.** Lean 4 v4.36.0, Mathlib (pinned). The whole development uses the module system
  (`module` / `public import` / `@[expose] public section`). There are 102 library modules (41,292
  lines under `TorquatoStillinger/`), and the largest file (`Jamming.lean`) has 4,009 lines (followed
  by `StationaryBernoulli.lean` at 3,237 lines).
- **Audit.** Zero `sorry`, no `native_decide`, no custom axioms. `Audit.lean` checks a curated
  audit list of 168 named declarations, all depending only on `propext`, `Classical.choice` and
  `Quot.sound`.
- **Palomar layout:**
  - `Challenge.lean` imports Mathlib only and copies the definitions verbatim inside namespace
    `TorquatoStillinger.Challenge`. It states three theorems:
    1. `TorquatoStillinger.Challenge.exists_strictlyJammed_saturated_not_hyperuniform`;
    2. `TorquatoStillinger.Challenge.original_torquato_stillinger_conjecture_false`;
    3. `TorquatoStillinger.Challenge.not_isGloballyStrictlyJammedStrong_of_isSaturated`.
  - `Solution.lean` mirrors `Challenge.lean`'s public imports and definitions verbatim and proves all
    three theorems via private imports from `TorquatoStillinger/`, and `comparator.json` /
    `formalization.yaml` hold the configuration and metadata.
- **Proof engineering notes worth a paragraph:**
  - rational and ℚ(√2) closed forms for stresses;
  - `decide +kernel` for combinatorics of words;
  - generated `linear_combination` certificates for the 3D closed forms (including `scripts/gen/gen_generic3d.py`);
  - a memory-bounded sequential build (-M 7168);
  - the module-system migration needed one tactic fix (`try constructor` after `norm_num`).
- **What is not formalized:**
  - §10.1–10.4 (3D jammed packings: Krawczyk existence, R1–R4 interval certificates); §10.5 IS formalized in `Laminate3DGeneric/`;
  - the general non-degenerate two-letter 2D substitution dichotomy (Conjecture 4.5 `[Heur]`);
  - §9 (heuristic) and classical dynamical-systems literature results (ergodicity from i.i.d. mixing, unique ergodicity from linear repetitivity, pure-point spectrum of two-letter Pisot substitutions).
- **AI disclosure (matching `formalization.yaml` v0.4, `.zenodo.json`, `README.md`, and Section 6.2 of `paper/main.pdf`):**
  all Lean 4 definitions, statements, proofs, companion scripts, and manuscript drafting were carried
  out by AI coding agents (Claude Opus 5.5 via Claude Code; Gemini 4 Neon via Google Antigravity)
  under the human author's problem selection, research direction, and review. The correctness of all
  formalized theorems rests independently on Lean 4's pure kernel; the `[CA]` parts rest on the
  archived outward-rounded interval arithmetic scripts.

---

## 12. Open problems and next steps

1. **Lean for 3D non-hyperuniformity with generic blocks.** (Done in `TorquatoStillinger/Laminate3DGeneric/`.)
2. **Formal 3D jamming.** This needs Krawczyk-type existence in Lean and large exact rational
   computations, which is hard without `native_decide`.
3. **2D strict jamming in the decaying-displacement sense.** (Done in `PeriodicJamming.lean`,
   alongside exact finite-periodic torus DTSC strict jamming.)
4. **Stationary bi-infinite Bernoulli point process & sharp O(M^{β-1}) Banach density rate.** (Done in `StationaryBernoulli.lean` and `NonPisot/BanachDensity.lean`.)
5. **The general non-degenerate 2D dichotomy** for two-letter substitutions (Conjecture 4.5), in Lean.
6. **Refined conjecture.**
   - Test the candidate global definition "bounded displacement from a periodic structure +
     unique ergodicity" beyond the Σ7 family.
   - Is the refined conjecture true under it?
7. **Higher dimensions.**
   - Find a gluable jammed interface unit in d = 4 (e.g., D₄ slabs with a coincidence rotation of
     the 3D layer lattice).
   - Prove the dimension-uniform law rigorously (ball Fourier decay
     |B̂_R(K)|² ≲ R^{d−1}|K|^{−(d+1)} plus a d-dimensional large sieve).
8. **Sharper hyperuniform rates.** Numerics suggest σ² ≈ R in 2D for periodic, TM and Fibonacci;
   prove O(R) for the vertical part.
9. **Physical relevance.**
   - Are Σ7 twin or twist boundaries realistic in jammed systems?
   - What are the compression protocols (SLP found the reconstructed interface spontaneously)?
   - What about polydisperse or rattler-containing variants?

---

## 13. Ideas, lessons and loose ends (do not lose)

- **Density contrast is the whole mechanism.** Two block types with different mass per height, both
  strictly jammed and seamlessly gluable, plus a block order whose discrepancy fluctuates strongly
  enough at scale R. Everything else is engineering.
- **Gluing requires a common "interface force pattern".** Jamming of arbitrary sequences reduces to
  finitely many local certificates:
  - a stress whose forces on contacts touching the interface unit agree across block types;
  - isotropic block virials;
  - local rigidity of pieces that overlap in at least one full layer.
- **Rigid motion propagation.** For open blocks, the only flex is a rotation about an in-plane axis,
  seen as the period jump G_n = −2H_n I₂. Periodicity or decay kills it.
- **The leading coefficient C is "density contrast × (PF-projected length)²".** It is independent
  of internal structure. That is why the 3D Pisot non-hyperuniformity is robust to the detailed
  block geometry.
- **Why the 2D Pisot laminates are hyperuniform but 3D ones need not be:** the kernel exponent
  (d − 1)/2 amplifies the vertical discrepancy by R^{d−1}, while the hyperuniform bar is R^d.
- **The Lean window identities are not special to eigen-lengths.** The alignment is combinatorial;
  only closed forms change.
- **Numerical lessons:**
  - SLP from scratch stalls on large cells, so glue certified units instead.
  - "Degree < 4" is not a rattler test; use a positive-spanning LP per sphere.
  - Delaunay hole estimates fail on skewed cells; use grid plus ascent.
  - HiGHS needs a scaled lower bound for very heterogeneous stresses.
  - Interval boxes must be wider than one ulp at the working precision, otherwise they silently
    collapse to points.
- **Definitional traps:**
  - Bounded-displacement "strong" jamming is vacuous (half-plane lift).
  - "Defect-free" cannot be local (local indistinguishability).
  - The 2003 definition of hyperuniformity (R^{d−1}) differs from the modern o(R^d) one;
    counterexamples should violate both.
- **Presentation advice:**
  - Lead with the 2D formal disproof.
  - Keep the refined conjecture as "constraints, not refutation".
  - Present the 3D results as computer-assisted, with scripts.
  - State novelty as "to our knowledge (search Nov–Dec 2026)".

---

## 14. References (to complete in TeX)

1. S. Torquato, F. H. Stillinger, *Local density fluctuations, hyperuniformity, and order metrics*, PRE 68, 041113 (2003); arXiv:cond-mat/0311532.
2. S. Torquato, F. H. Stillinger, *Multiplicity of generation, selection, and classification procedures for jammed hard-particle packings*, J. Phys. Chem. B 105, 11849 (2001).
3. A. Donev, S. Torquato, F. H. Stillinger, R. Connelly, *A linear programming algorithm to test for jamming in hard-sphere packings*, J. Comput. Phys. 197, 139 (2004); arXiv:cond-mat/0208502.
4. S. Torquato, F. H. Stillinger, *Jammed hard-particle packings: From Kepler to Bernal and beyond*, Rev. Mod. Phys. 82, 2633 (2010); arXiv:1008.2982.
5. S. Torquato, *Hyperuniform states of matter*, Phys. Rep. (2018); arXiv:1801.06924.
6. S. Torquato, *Perspective: Basic understanding of condensed phases of matter via packing models*, J. Chem. Phys. 149, 020901 (2018); arXiv:1805.04468.
7. S. Torquato, *Structural characterization of many-particle systems on approach to hyperuniform states*, PRE 103, 052126 (2021); arXiv:2103.14989.
8. M. J. Godfrey, M. A. Moore, *Absence of hyperuniformity in amorphous hard-sphere packings of nonvanishing complexity*, arXiv:1804.04927.
9. E. C. Oğuz, J. E. S. Socolar, P. J. Steinhardt, S. Torquato, *Hyperuniformity and anti-hyperuniformity in one-dimensional substitution tilings*, arXiv:1806.10641.
10. D. Roca (D. Roca González), *Hyperuniformity of self-similar point processes*, arXiv:2310.20517 (rigorous sufficient condition for hyperuniformity of substitution tilings, d ∈ {1, 2}).
11. C. E. Maher, Y. Jiao, S. Torquato, *Hyperuniformity of maximally random jammed packings of hyperspheres across spatial dimensions*, arXiv:2311.06970; C. E. Maher, S. Torquato, *Hyperuniformity scaling of maximally random jammed packings of two-dimensional binary disks*, arXiv:2412.10883.
12. S. Atkinson, G. Zhang, A. B. Hopkins, S. Torquato, *Critical slowing down and hyperuniformity on approach to jamming*, PRE 94, 012902 (2016); arXiv:1606.05227.
13. S. Torquato, Y. Jiao, *Robust algorithm to generate a diverse class of dense disordered and ordered sphere packings via linear programming*, PRE 82, 061302 (2010); arXiv:1008.2747 (sequential linear programming / Torquato–Jiao algorithm).
14. D. G. Kendall (lattice points in circles; mean-square error), and the van der Corput lemma (standard references).
15. Montgomery–Vaughan / Selberg large sieve (standard references).
16. Krawczyk operator / interval Newton (standard references); mpmath, sympy, HiGHS.
17. Mathlib Community, *The Lean mathematical library*; Lean 4.

## Appendix A. Reproducibility

- **Lean:**
  - `bash scripts/verify.sh` (sequential, low memory; builds all 102 library modules, `TorquatoStillinger`, `Challenge`, `Solution`, and runs `Audit.lean`);
  - `lake --old build Challenge && lake --old build Solution` (sequential single-target builds);
  - `lake --old env lean -M 7168 -j 2 Audit.lean`.
- **3D certificates** (in `experiments/`):
  - `hiprec.py`, `certify_template.py`, `certify.py` (existence);
  - `cert_R1.py`, `cert_R2.py`, `cert_R2b.py`, `cert_R3.py`, `cert_R4.py`, `cert_R1R4b.py`;
  - `symbolic_window.py`, `symbolic_check.py` (window identity);
  - `vert_check.py`, `vert_d.py` (numerics).
- **Detailed working notes:**
  - `notes/direction_C.md` (3D, §§1–10);
  - `notes/defect_hierarchy.md`, `notes/nonpisot_counterexample.md`, `notes/pisot_hyperuniform.md`;
  - `notes/critical_case.md`, `notes/laminate3d.md`, `notes/large_sieve.md`;
  - `notes/WORKLOG.md`.
