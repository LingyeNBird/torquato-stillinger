module

public import TorquatoStillinger.Packing
public import TorquatoStillinger.Saturation
public import TorquatoStillinger.Jamming
public import TorquatoStillinger.NonHyperuniform

@[expose] public section


/-!
# Formal Disproof of the Original Torquato–Stillinger (2003) Conjecture

This module assembles the headline counterexample theorems disproving the **original**
Torquato–Stillinger conjecture (Torquato & Stillinger, *Phys. Rev. E* **68**, 041113, 2003):

> *"Any strictly jammed, saturated infinite packing of identical spheres in $\mathbb{R}^d$ is
> hyperuniform."*

We construct an explicit uncountable family `Sigma7Packing ω ⊆ ℝ²` (indexed by arbitrary
bi-infinite slab-thickness sequences `ω : ℤ → Bool`) of identical unit-diameter spheres built
from $\Sigma 7$ twin-boundary triangular-lattice slabs of two distinct densities
(Block A: $H = 6$, $\rho_A \approx 1.0146$; Block B: $H = 9$, $\rho_B \approx 1.0574$).

## Headline Results (Zero `sorry`, Standard Lean Axioms Only)

1. **`sigma7_family_strictlyJammed_and_saturated`**:
   For **every** `ω : ℤ → Bool`, `Sigma7Packing ω` is an infinite, valid unit-diameter sphere
   packing that is **uniformly saturated** (covering radius $< 1$) and **strictly jammed**
   (locally jammed with zero rattlers, collectively jammed, and globally strictly jammed against
   all non-volume-increasing macroscopic linear strains and bounded microscopic rearrangements).

2. **`disproof_original_torquato_stillinger_deterministic`**:
   The explicit deterministic packing `Sigma7Packing ω_run` is infinite, valid, uniformly
   saturated, strictly jammed, and possesses a well-defined uniform global number density
   `rhoBarRun = 30 / (L * (hA + hB))`, yet has giant `Ω(R⁴)` spatial number variance for all
   `R ≥ 4000` and all candidate means `μ : ℝ`, hence `¬ IsHyperuniformDeterministic`.

3. **`disproof_original_torquato_stillinger_euclidean`**:
   Explicit isometric transport of `Sigma7Packing ω_run` into Mathlib's standard
   `EuclideanSpace ℝ (Fin 2)` via `vec2ToEuc`, establishing non-overlap (`1 ≤ dist p q`),
   uniform saturation (`∃ r < 1, ∀ x, ∃ p ∈ E, dist x p ≤ r`), strict jamming, uniform
   global density, and non-hyperuniformity directly in `EuclideanSpace ℝ (Fin 2)`.

4. **`disproof_original_torquato_stillinger_random`**:
   In the i.i.d. Bernoulli random slab ensemble (`extendSeq M ξ`, `ξ : Fin (2 * M) → Bool`
   uniform, with uniform horizontal phase `x₀ ∈ [0, L)`), **every** realization is an infinite,
   valid, uniformly saturated, strictly jammed sphere packing, yet the ensemble number variance
   satisfies `bernoulliEnsembleVar R ≥ (1 / 1000) * R³` for all `R ≥ 10⁸`, so
   `bernoulliEnsembleVar R / R² → +∞`.
-/

namespace TorquatoStillinger

open Filter
open scoped Topology

/-- **Universal family theorem**: for EVERY bi-infinite slab sequence `ω : ℤ → Bool`,
`Sigma7Packing ω` is an infinite, valid, uniformly saturated, strictly jammed packing of
identical unit-diameter spheres in `ℝ²`. -/
theorem sigma7_family_strictlyJammed_and_saturated (ω : ℤ → Bool) :
    (Sigma7Packing ω).Infinite ∧
    IsSpherePacking (Sigma7Packing ω) ∧
    IsUniformlySaturated (Sigma7Packing ω) ∧
    IsSaturated (Sigma7Packing ω) ∧
    IsStrictlyJammed (Sigma7Packing ω) :=
  ⟨sigma7_infinite ω,
   sigma7_isSpherePacking ω,
   sigma7_isUniformlySaturated ω,
   sigma7_isSaturated ω,
   sigma7_strictlyJammed ω⟩

/-- **Headline Disproof 1 (Deterministic Counterexample)**:
There exists an explicit infinite packing `X ⊆ ℝ²` of identical unit-diameter spheres
(`X = Sigma7Packing ω_run`) which is:
1. infinite and non-overlapping (`IsSpherePacking X`),
2. uniformly saturated (`IsUniformlySaturated X`, hence `IsSaturated X`),
3. strictly jammed (`IsStrictlyJammed X`: locally, collectively, and globally strictly jammed),
4. endowed with a well-defined uniform global number density `rhoBarRun`,
5. yet exhibits giant `Ω(R⁴)` spatial number fluctuations (`∀ R ≥ 4000, ∀ μ, ...`),
   and therefore is **not hyperuniform** (`¬ IsHyperuniformDeterministic X`). -/
theorem disproof_original_torquato_stillinger_deterministic :
    ∃ X : Set Vec2,
      X.Infinite ∧
      IsSpherePacking X ∧
      IsUniformlySaturated X ∧
      IsSaturated X ∧
      IsStrictlyJammed X ∧
      Tendsto
        (fun M : ℝ => ((X ∩ (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)).ncard : ℝ) / (2 * M) ^ 2)
        atTop (nhds rhoBarRun) ∧
      (∀ R : ℝ, 4000 ≤ R → ∀ μ : ℝ, ∃ M₀ : ℝ, ∀ M ≥ M₀,
        (1 : ℝ) / 100000 * R ^ 4 ≤ boxSpatialVar X M R μ) ∧
      ¬ IsHyperuniformDeterministic X :=
  ⟨Sigma7Packing ω_run,
   sigma7_infinite ω_run,
   sigma7_isSpherePacking ω_run,
   sigma7_isUniformlySaturated ω_run,
   sigma7_isSaturated ω_run,
   sigma7_strictlyJammed ω_run,
   omega_run_has_uniform_density,
   omega_run_variance_lower_bound,
   omega_run_not_hyperuniform⟩

/-- `vec2ToEuc : Vec2 → EuclideanSpace ℝ (Fin 2)` is bijective (isometric equivalence). -/
lemma vec2ToEuc_injective : Function.Injective vec2ToEuc := by
  intro u v h
  have hd : dist (vec2ToEuc u) (vec2ToEuc v) = 0 := by rw [h, dist_self]
  rw [dist_vec2ToEuc] at hd
  have h0 : distSq u v = 0 := by
    have := Real.sqrt_eq_zero (distSq_nonneg u v) |>.mp hd
    exact this
  exact (distSq_eq_zero_iff u v).mp h0

lemma vec2ToEuc_surjective : Function.Surjective vec2ToEuc := by
  intro y
  refine ⟨(y 0, y 1), ?_⟩
  ext i
  fin_cases i <;> simp [vec2ToEuc, EuclideanSpace.equiv]

/-- **Headline Disproof 2 (Direct `EuclideanSpace ℝ (Fin 2)` Formulation)**:
Directly in Mathlib's `EuclideanSpace ℝ (Fin 2)` with its standard metric `dist`, the image
`E := vec2ToEuc '' Sigma7Packing ω_run` is an infinite unit-diameter sphere packing
(`∀ p ∈ E, ∀ q ∈ E, p ≠ q → 1 ≤ dist p q`) that is uniformly saturated
(`∃ r < 1, ∀ x, ∃ p ∈ E, dist x p ≤ r`), strictly jammed (in `Vec2` via `vec2ToEuc`),
has uniform global density `rhoBarRun`, and fails hyperuniformity (`¬ IsHyperuniformDeterministic`). -/
theorem disproof_original_torquato_stillinger_euclidean :
    ∃ (X : Set Vec2),
      let E : Set (EuclideanSpace ℝ (Fin 2)) := vec2ToEuc '' X
      E.Infinite ∧
      (∀ p ∈ E, ∀ q ∈ E, p ≠ q → 1 ≤ dist p q) ∧
      (∃ r : ℝ, r < 1 ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ∃ p ∈ E, dist x p ≤ r) ∧
      IsStrictlyJammed X ∧
      Tendsto
        (fun M : ℝ => ((X ∩ (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)).ncard : ℝ) / (2 * M) ^ 2)
        atTop (nhds rhoBarRun) ∧
      ¬ IsHyperuniformDeterministic X := by
  refine ⟨Sigma7Packing ω_run, ?_, ?_, ?_, sigma7_strictlyJammed ω_run,
    omega_run_has_uniform_density, omega_run_not_hyperuniform⟩
  · exact (sigma7_infinite ω_run).image vec2ToEuc_injective.injOn
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    have hpq : p ≠ q := fun h => hne (congrArg vec2ToEuc h)
    exact (one_le_dist_vec2ToEuc_iff p q).mpr (sigma7_isSpherePacking ω_run p hp q hq hpq)
  · obtain ⟨ρ, hρ, hcov⟩ := sigma7_isUniformlySaturated ω_run
    refine ⟨Real.sqrt (max ρ 0), ?_, fun x => ?_⟩
    · have hmax : max ρ 0 < 1 := max_lt hρ zero_lt_one
      calc Real.sqrt (max ρ 0) < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_max_right ρ 0) hmax
        _ = 1 := Real.sqrt_one
    · obtain ⟨u, rfl⟩ := vec2ToEuc_surjective x
      obtain ⟨p, hp, hdist⟩ := hcov u
      refine ⟨vec2ToEuc p, ⟨p, hp, rfl⟩, ?_⟩
      rw [dist_vec2ToEuc]
      exact Real.sqrt_le_sqrt (le_trans hdist (le_max_left ρ 0))

/-- **Headline Disproof 3 (i.i.d. Bernoulli Random Slab Ensemble)**:
1. For **every** radius `R` and **every** realization `ξ : Fin (2 * numBlocksForR R) → Bool`,
   the resulting infinite packing `Sigma7Packing (extendSeq (numBlocksForR R) ξ)` is an
   infinite, valid, uniformly saturated, strictly jammed unit-diameter sphere packing;
2. Yet the ensemble number variance over i.i.d. uniform block choices `ξ` and independent
   uniform horizontal phase `x₀ ∈ [0, L)` satisfies `bernoulliEnsembleVar R ≥ (1 / 1000) * R³`
   for all `R ≥ 10⁸`, hence `bernoulliEnsembleVar R / R² → +∞` (giant `Ω(R³)` fluctuations). -/
theorem disproof_original_torquato_stillinger_random :
    (∀ (R : ℝ) (ξ : Fin (2 * numBlocksForR R) → Bool),
      let X := Sigma7Packing (extendSeq (numBlocksForR R) ξ)
      X.Infinite ∧
      IsSpherePacking X ∧
      IsUniformlySaturated X ∧
      IsSaturated X ∧
      IsStrictlyJammed X) ∧
    (∀ R : ℝ, 100000000 ≤ R → (1 : ℝ) / 1000 * R ^ 3 ≤ bernoulliEnsembleVar R) ∧
    Tendsto (fun R : ℝ => bernoulliEnsembleVar R / R ^ 2) atTop atTop :=
  ⟨fun R ξ => sigma7_family_strictlyJammed_and_saturated (extendSeq (numBlocksForR R) ξ),
   bernoulli_ensemble_var_ge_cubic,
   bernoulli_ensemble_not_hyperuniform⟩

end TorquatoStillinger
