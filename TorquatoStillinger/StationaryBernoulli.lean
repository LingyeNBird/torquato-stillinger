module

public import TorquatoStillinger.NonHyperuniform
public import TorquatoStillinger.PeriodicJamming
public import TorquatoStillinger.Saturation
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-!
# Stationary Bi-Infinite i.i.d. Bernoulli Slab Point Process

This module lifts the finite-window Bernoulli ensemble of `NonHyperuniform.lean` to a **single,
fixed, translation-invariant (stationary)** bi-infinite point process `Φ` on `ℝ²` via Palm
inversion:

* Sample space: `StatSample := (ℤ → Bool) × ℝ × ℝ`, representing `(ω, x₀, y₀)`.
* Base sequence law: `iidSeqMeasure := Measure.infinitePi (fun _ : ℤ => bernHalf)` on `ℤ → Bool`,
  which is shift-invariant under `shiftSeq k ω n = ω (n + k)`.
* Fundamental Palm domain: `statDomain := { (ω, x₀, y₀) | 0 ≤ x₀ < L ∧ 0 ≤ y₀ < blockHeight (ω 0) }`,
  carrying total mass `statNormConst = L * (hA + hB) / 2` under `iidSeqMeasure ⊗ Leb ⊗ Leb`.
* Normalized stationary probability measure: `statMeasure` on `StatSample` (giving length-biased
  probabilities `hA / (hA + hB)` and `hB / (hA + hB)` to `ω 0`, uniform `(x₀, y₀)` on
  `[0, L) × [0, blockHeight (ω 0))`, and independent i.i.d. `Bernoulli(1/2)` blocks `(ω n)_{n ≠ 0}`).
* Random packing: `statPacking (ω, x₀, y₀) = translateSet (x₀, y₀) (Sigma7Packing ω)`.

## Main theorems (zero `sorry`, standard axioms only)

1. `statMeasure_isProbabilityMeasure`: `statMeasure` is a single fixed probability measure
   independent of `R`.
2. `statPacking_universal`: every realization of `statPacking z` is infinite, non-overlapping,
   uniformly saturated, strictly jammed, and horizontally periodic / vertically decaying strictly
   jammed (`IsDecayingStrictlyJammed`).
3. `statMeasure_shift_measurePreserving` & `statPacking_shift`: for every translation vector
   `v ∈ ℝ²`, the explicit bijection `statShift v` preserves `statMeasure` and translates
   `statPacking z` by `-v`, proving exact 2D stationarity (`statBallCount_identDistrib`).
4. `statBallCount_mean`: for every `v ∈ ℝ²` and `R ≥ 0`,
   `∫ z, (ballCount (statPacking z) v R : ℝ) ∂statMeasure = rhoBarRun * Real.pi * R ^ 2`.
5. `stationary_bernoulli_var_ge_cubic` & `stationary_bernoulli_not_hyperuniform`:
   for every `R ≥ 10⁸` and every `μ : ℝ`,
   `(1 / 1000) * R ^ 3 ≤ ∫ z, ((ballCount (statPacking z) (0, 0) R : ℝ) - μ) ^ 2 ∂statMeasure`,
   hence `statBallCountVar R / R ^ 2 → +∞` as `R → ∞`.
-/

namespace TorquatoStillinger

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

/-! ### 1. Sample space, i.i.d. sequence measure, and Palm-stationary measure -/

/-- Sample point `(ω, x₀, y₀)` for the stationary bi-infinite Bernoulli slab point process. -/
abbrev StatSample := (ℤ → Bool) × ℝ × ℝ

/-- Fair Bernoulli(1/2) probability measure on `Bool`. -/
def bernHalf : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

instance bernHalf_isProbabilityMeasure : IsProbabilityMeasure bernHalf := by
  refine ⟨?_⟩
  simp only [bernHalf, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

lemma bernHalf_singleton_false : bernHalf {false} = 1 / 2 := by
  simp [bernHalf]

lemma bernHalf_singleton_true : bernHalf {true} = 1 / 2 := by
  simp [bernHalf]

/-- Bi-infinite i.i.d. fair Bernoulli(1/2) product measure on `ℤ → Bool`. -/
def iidSeqMeasure : Measure (ℤ → Bool) :=
  Measure.infinitePi (fun _ : ℤ => bernHalf)

instance iidSeqMeasure_isProbabilityMeasure : IsProbabilityMeasure iidSeqMeasure := by
  unfold iidSeqMeasure; infer_instance

/-- Integer shift of a bi-infinite slab sequence: `(shiftSeq k ω) n = ω (n + k)`. -/
def shiftSeq (k : ℤ) (ω : ℤ → Bool) : ℤ → Bool := fun n => ω (n + k)

lemma shiftSeq_zero (ω : ℤ → Bool) : shiftSeq 0 ω = ω := by
  ext n; simp [shiftSeq]

lemma shiftSeq_add (k₁ k₂ : ℤ) (ω : ℤ → Bool) :
    shiftSeq k₁ (shiftSeq k₂ ω) = shiftSeq (k₁ + k₂) ω := by
  ext n; simp [shiftSeq, add_assoc]

lemma measurable_shiftSeq (k : ℤ) : Measurable (shiftSeq k) :=
  measurable_pi_iff.mpr (fun n => measurable_pi_apply (n + k))

/-- `iidSeqMeasure` is invariant under every integer shift `shiftSeq k`. -/
theorem iidSeqMeasure_shift_measurePreserving (k : ℤ) :
    MeasurePreserving (shiftSeq k) iidSeqMeasure iidSeqMeasure where
  measurable := measurable_shiftSeq k
  map_eq := by
    have hfun : shiftSeq k = MeasurableEquiv.piCongrLeft (fun _ : ℤ => Bool) (Equiv.addRight (-k)) := by
      ext ω n
      simp [shiftSeq, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hfun]
    exact Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => bernHalf) (Equiv.addRight (-k))

lemma measurableSet_eval_zero (b : Bool) : MeasurableSet {ω : ℤ → Bool | ω 0 = b} := by
  have h : {ω : ℤ → Bool | ω 0 = b} = (fun ω : ℤ → Bool => ω 0) ⁻¹' {b} := rfl
  rw [h]
  exact (measurable_pi_apply (0 : ℤ)) (measurableSet_singleton b)

/-- Fundamental Palm domain `0 ≤ x₀ < L` and `0 ≤ y₀ < blockHeight (ω 0)`. -/
def statDomain : Set StatSample :=
  { z | 0 ≤ z.2.1 ∧ z.2.1 < L ∧ 0 ≤ z.2.2 ∧ z.2.2 < blockHeight (z.1 0) }

lemma statDomain_eq_union :
    statDomain =
      (({ω : ℤ → Bool | ω 0 = false} ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) hA)) ∪
       ({ω : ℤ → Bool | ω 0 = true}  ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) hB))) := by
  ext ⟨ω, x0, y0⟩
  simp only [statDomain, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Ico]
  cases ω 0
  · simp [hA, and_assoc]
  · simp [hB, and_assoc]

lemma measurableSet_statDomain : MeasurableSet statDomain := by
  rw [statDomain_eq_union]
  exact ((measurableSet_eval_zero false).prod (measurableSet_Ico.prod measurableSet_Ico)).union
    ((measurableSet_eval_zero true).prod (measurableSet_Ico.prod measurableSet_Ico))

/-- Normalization constant `L * (hA + hB) / 2` (total mass of `statDomain`). -/
def statNormConst : ℝ := L * (hA + hB) / 2

lemma statNormConst_pos : 0 < statNormConst := by
  unfold statNormConst
  have := L_pos; have := hA_pos; have := hB_pos
  positivity

/-- Ambient unnormalized product measure `iidSeqMeasure ⊗ Leb ⊗ Leb` on `StatSample`. -/
def statAmbientMeasure : Measure StatSample :=
  iidSeqMeasure.prod (volume.prod volume)

/-- Unnormalized measure restricted to `statDomain`. -/
def statRawMeasure : Measure StatSample :=
  statAmbientMeasure.restrict statDomain

/-- Single, fixed, stationary probability measure on `StatSample`. -/
def statMeasure : Measure StatSample :=
  (ENNReal.ofReal statNormConst)⁻¹ • statRawMeasure

lemma iidSeqMeasure_eval_zero_false : iidSeqMeasure {ω : ℤ → Bool | ω 0 = false} = 1 / 2 := by
  have h : {ω : ℤ → Bool | ω 0 = false} = (fun ω : ℤ → Bool => ω 0) ⁻¹' {false} := rfl
  rw [h, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton false)]
  unfold iidSeqMeasure
  rw [Measure.infinitePi_map_eval, bernHalf_singleton_false]

lemma iidSeqMeasure_eval_zero_true : iidSeqMeasure {ω : ℤ → Bool | ω 0 = true} = 1 / 2 := by
  have h : {ω : ℤ → Bool | ω 0 = true} = (fun ω : ℤ → Bool => ω 0) ⁻¹' {true} := rfl
  rw [h, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true)]
  unfold iidSeqMeasure
  rw [Measure.infinitePi_map_eval, bernHalf_singleton_true]

lemma statAmbientMeasure_statDomain :
    statAmbientMeasure statDomain = ENNReal.ofReal statNormConst := by
  rw [statDomain_eq_union]
  have hdisj : Disjoint
      ({ω : ℤ → Bool | ω 0 = false} ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) hA))
      ({ω : ℤ → Bool | ω 0 = true}  ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) hB)) := by
    rw [Set.disjoint_left]
    rintro ⟨ω, x0, y0⟩ ⟨h1, _⟩ ⟨h2, _⟩
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2; cases h2
  have ht_meas : MeasurableSet ({ω : ℤ → Bool | ω 0 = true} ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) hB)) :=
    (measurableSet_eval_zero true).prod (measurableSet_Ico.prod measurableSet_Ico)
  rw [measure_union hdisj ht_meas]
  unfold statAmbientMeasure
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      iidSeqMeasure_eval_zero_false, iidSeqMeasure_eval_zero_true,
      Real.volume_Ico, Real.volume_Ico, Real.volume_Ico, sub_zero, sub_zero, sub_zero]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  rw [hhalf,
      ← ENNReal.ofReal_mul (le_of_lt L_pos),
      ← ENNReal.ofReal_mul (le_of_lt L_pos),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_add (by have := L_pos; have := hA_pos; positivity)
                           (by have := L_pos; have := hB_pos; positivity)]
  congr 1
  unfold statNormConst; ring

/-- `statMeasure` is a probability measure on `StatSample` (fixed independently of `R`). -/
instance statMeasure_isProbabilityMeasure : IsProbabilityMeasure statMeasure := by
  refine ⟨?_⟩
  unfold statMeasure statRawMeasure
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, statAmbientMeasure_statDomain]
  have hne0 : ENNReal.ofReal statNormConst ≠ 0 := by
    simp [statNormConst_pos]
  exact ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top

lemma statMeasure_integral_eq (f : StatSample → ℝ) :
    ∫ z, f z ∂statMeasure = (1 / statNormConst) * ∫ z in statDomain, f z ∂statAmbientMeasure := by
  unfold statMeasure statRawMeasure
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (le_of_lt statNormConst_pos), one_div]

/-! ### 2. Translated packings and universal realization properties -/

/-- Translate a point set `X ⊆ ℝ²` by `-v`: `translateSet v X = { p - v | p ∈ X }`. -/
def translateSet (v : Vec2) (X : Set Vec2) : Set Vec2 :=
  (fun p => vsub p v) '' X

/-- The stationary random disk packing `Φ(ω, x₀, y₀) = Sigma7Packing ω - (x₀, y₀)`. -/
def statPacking (z : StatSample) : Set Vec2 :=
  translateSet (z.2.1, z.2.2) (Sigma7Packing z.1)

lemma vsub_injective_left (v : Vec2) : Function.Injective (fun p : Vec2 => vsub p v) := by
  intro p q h
  have h1 : p.1 - v.1 = q.1 - v.1 := congrArg Prod.fst h
  have h2 : p.2 - v.2 = q.2 - v.2 := congrArg Prod.snd h
  exact Prod.ext (by linarith) (by linarith)

lemma distSq_vsub_right (p q v : Vec2) : distSq (vsub p v) (vsub q v) = distSq p q := by
  unfold distSq normSq dot vsub; ring

lemma vsub_vsub_cancel_right (p q v : Vec2) : vsub (vsub q v) (vsub p v) = vsub q p := by
  unfold vsub; ext <;> dsimp <;> ring

lemma translateSet_vadd (v₁ v₂ : Vec2) (X : Set Vec2) :
    translateSet v₁ (translateSet v₂ X) = translateSet (vadd v₁ v₂) X := by
  ext q
  simp only [translateSet, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨p, hp, ?_⟩
    unfold vsub vadd; ext <;> dsimp <;> ring
  · rintro ⟨p, hp, rfl⟩
    refine ⟨vsub p v₂, ⟨p, hp, rfl⟩, ?_⟩
    unfold vsub vadd; ext <;> dsimp <;> ring

lemma translateSet_infinite {X : Set Vec2} (h : X.Infinite) (v : Vec2) :
    (translateSet v X).Infinite :=
  h.image (vsub_injective_left v).injOn

lemma translateSet_isSpherePacking {X : Set Vec2} (h : IsSpherePacking X) (v : Vec2) :
    IsSpherePacking (translateSet v X) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
  rw [distSq_vsub_right]
  exact h p hp q hq (fun heq => hne (by rw [heq]))

lemma translateSet_isUniformlySaturated {X : Set Vec2} (h : IsUniformlySaturated X) (v : Vec2) :
    IsUniformlySaturated (translateSet v X) := by
  rcases h with ⟨ρ, hρ, hcov⟩
  refine ⟨ρ, hρ, fun x => ?_⟩
  rcases hcov (vadd x v) with ⟨p, hp, hdist⟩
  refine ⟨vsub p v, ⟨p, hp, rfl⟩, ?_⟩
  have hEq : distSq x (vsub p v) = distSq (vadd x v) p := by
    unfold distSq normSq dot vsub vadd; ring
  rwa [hEq]

lemma translateSet_isContact_iff {X : Set Vec2} (v p q : Vec2) :
    IsContact (translateSet v X) (vsub p v) (vsub q v) ↔ IsContact X p q := by
  unfold IsContact
  simp only [translateSet, Set.mem_image, distSq_vsub_right]
  constructor
  · rintro ⟨⟨p', hp', hp_eq⟩, ⟨q', hq', hq_eq⟩, hd⟩
    have hp'' := vsub_injective_left v hp_eq
    have hq'' := vsub_injective_left v hq_eq
    subst hp''; subst hq''
    exact ⟨hp', hq', hd⟩
  · rintro ⟨hp, hq, hd⟩
    exact ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hd⟩

lemma translateSet_isLocallyJammed {X : Set Vec2} (h : IsLocallyJammed X) (v : Vec2) :
    IsLocallyJammed (translateSet v X) := by
  rintro _ ⟨p, hp, rfl⟩ w hw
  refine h p hp w (fun q hq => ?_)
  have hc : IsContact (translateSet v X) (vsub p v) (vsub q v) :=
    (translateSet_isContact_iff v p q).mpr hq
  have h1 := hw (vsub q v) hc
  rwa [vsub_vsub_cancel_right] at h1

lemma translateSet_isCollectivelyJammed {X : Set Vec2} (h : IsCollectivelyJammed X) (v : Vec2) :
    IsCollectivelyJammed (translateSet v X) := by
  intro F w hflex hsupp
  let F' : Finset Vec2 := F.image (fun q => vadd q v)
  let w' : Vec2 → Vec2 := fun p => w (vsub p v)
  have hflex' : IsInfinitesimalFlex X w' := by
    intro p q hc
    have h1 := hflex (vsub p v) (vsub q v) ((translateSet_isContact_iff v p q).mpr hc)
    rwa [vsub_vsub_cancel_right] at h1
  have hsupp' : ∀ p ∈ X, p ∉ F' → w' p = (0, 0) := by
    intro p hp hpF'
    apply hsupp (vsub p v) ⟨p, hp, rfl⟩
    intro hmem
    apply hpF'
    refine Finset.mem_image.mpr ⟨vsub p v, hmem, ?_⟩
    unfold vadd vsub; ext <;> dsimp <;> ring
  have hzero := h F' w' hflex' hsupp'
  rintro _ ⟨p, hp, rfl⟩
  exact hzero p hp

lemma translateSet_isGloballyStrictlyJammed {X : Set Vec2} (h : IsGloballyStrictlyJammed X) (v : Vec2) :
    IsGloballyStrictlyJammed (translateSet v X) := by
  intro A u M htr hM hflex
  let u' : Vec2 → Vec2 := fun p => u (vsub p v)
  have hflex' : IsInfinitesimalFlex X (fun p => vadd (A.mulVec p) (u' p)) := by
    intro p q hc
    have h1 := hflex (vsub p v) (vsub q v) ((translateSet_isContact_iff v p q).mpr hc)
    rw [vsub_vsub_cancel_right] at h1
    have hdiff : vsub (vadd (A.mulVec q) (u' q)) (vadd (A.mulVec p) (u' p)) =
        vsub (vadd (A.mulVec (vsub q v)) (u (vsub q v)))
             (vadd (A.mulVec (vsub p v)) (u (vsub p v))) := by
      unfold u' vsub vadd Mat2.mulVec; ext <;> dsimp <;> ring
    rwa [hdiff]
  have hM' : ∀ p ∈ X, normSq (u' p) ≤ M := fun p hp => hM (vsub p v) ⟨p, hp, rfl⟩
  exact h A u' M htr hM' hflex'

lemma translateSet_isStrictlyJammed {X : Set Vec2} (h : IsStrictlyJammed X) (v : Vec2) :
    IsStrictlyJammed (translateSet v X) :=
  ⟨translateSet_isLocallyJammed h.1 v,
   translateSet_isCollectivelyJammed h.2.1 v,
   translateSet_isGloballyStrictlyJammed h.2.2 v⟩

lemma translateSet_isDecayingStrictlyJammed {X : Set Vec2} {T₁ : ℝ}
    (h : IsDecayingStrictlyJammed X T₁) (v : Vec2) :
    IsDecayingStrictlyJammed (translateSet v X) T₁ := by
  intro A u htr hper hdec hflex
  let u' : Vec2 → Vec2 := fun p => u (vsub p v)
  have hper' : ∀ p ∈ X, u' (p.1 + T₁, p.2) = u' p := by
    intro p hp
    have h1 := hper (vsub p v) ⟨p, hp, rfl⟩
    have heq : ((vsub p v).1 + T₁, (vsub p v).2) = vsub (p.1 + T₁, p.2) v := by
      unfold vsub; apply Prod.ext <;> dsimp; ring
    rwa [heq] at h1
  have hdec' : ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ p ∈ X, Y ≤ |p.2| → normSq (u' p) ≤ ε := by
    intro ε hε
    obtain ⟨Y, hY⟩ := hdec ε hε
    refine ⟨Y + |v.2|, fun p hp hpY => ?_⟩
    apply hY (vsub p v) ⟨p, hp, rfl⟩
    have htri : |p.2| ≤ |p.2 - v.2| + |v.2| := by
      have := abs_add_le (p.2 - v.2) v.2
      simpa [sub_add_cancel] using this
    change Y ≤ |p.2 - v.2|
    linarith only [hpY, htri]
  have hflex' : IsInfinitesimalFlex X (fun p => vadd (A.mulVec p) (u' p)) := by
    intro p q hc
    have h1 := hflex (vsub p v) (vsub q v) ((translateSet_isContact_iff v p q).mpr hc)
    rw [vsub_vsub_cancel_right] at h1
    have hdiff : vsub (vadd (A.mulVec q) (u' q)) (vadd (A.mulVec p) (u' p)) =
        vsub (vadd (A.mulVec (vsub q v)) (u (vsub q v)))
             (vadd (A.mulVec (vsub p v)) (u (vsub p v))) := by
      unfold u' vsub vadd Mat2.mulVec; ext <;> dsimp <;> ring
    rwa [hdiff]
  obtain ⟨hskew, hzero⟩ := h A u' htr hper' hdec' hflex'
  refine ⟨hskew, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hzero p hp

/-- **Every realization of the stationary Bernoulli point process** is infinite, non-overlapping,
uniformly saturated, saturated, strictly jammed, and horizontally periodic / vertically decaying
strictly jammed. -/
theorem statPacking_universal (z : StatSample) :
    (statPacking z).Infinite ∧
    IsSpherePacking (statPacking z) ∧
    IsUniformlySaturated (statPacking z) ∧
    IsSaturated (statPacking z) ∧
    IsStrictlyJammed (statPacking z) ∧
    (∀ M₀ : ℕ, 0 < M₀ → IsDecayingStrictlyJammed (statPacking z) ((M₀ : ℝ) * L)) := by
  have hus := translateSet_isUniformlySaturated (sigma7_isUniformlySaturated z.1) (z.2.1, z.2.2)
  exact ⟨translateSet_infinite (sigma7_infinite z.1) _,
    translateSet_isSpherePacking (sigma7_isSpherePacking z.1) _,
    hus, hus.isSaturated,
    translateSet_isStrictlyJammed (sigma7_strictlyJammed z.1) _,
    fun M₀ hM₀ => translateSet_isDecayingStrictlyJammed (sigma7_decayingStrictlyJammed z.1 M₀ hM₀) _⟩

/-! ### 3. Exact 2D translation invariance (stationarity via Palm inversion) -/

/-- Exact vertical elevation shift identity:
`blockBaseY (shiftSeq k ω) n = blockBaseY ω (n + k) - blockBaseY ω k`. -/
lemma blockBaseY_shiftSeq (ω : ℤ → Bool) (k n : ℤ) :
    blockBaseY (shiftSeq k ω) n = blockBaseY ω (n + k) - blockBaseY ω k := by
  induction n using Int.induction_on with
  | zero => simp [blockBaseY_zero]
  | succ m ih =>
    rw [blockBaseY_succ, ih, show (m : ℤ) + 1 + k = ((m : ℤ) + k) + 1 by ring,
        blockBaseY_succ]
    simp only [shiftSeq]; ring
  | pred m ih =>
    rw [blockBaseY_pred, ih, show (-(m : ℤ)) - 1 + k = (-(m : ℤ) + k) - 1 by ring,
        blockBaseY_pred]
    simp only [shiftSeq, show (-(m : ℤ)) - 1 + k = (-(m : ℤ) + k) - 1 by ring]
    ring

/-- Shifting the slab sequence by `k` translates `Sigma7Packing ω` vertically by `-blockBaseY ω k`. -/
lemma sigma7Packing_shiftSeq (ω : ℤ → Bool) (k : ℤ) :
    Sigma7Packing (shiftSeq k ω) = translateSet (0, blockBaseY ω k) (Sigma7Packing ω) := by
  ext p
  simp only [Sigma7Packing, translateSet, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨⟨n, isD, layer, hlayer, m⟩, rfl⟩
    have hlayer' : layer < blockH (ω (n + k)) := hlayer
    refine ⟨sitePos ω ⟨n + k, isD, layer, hlayer', m⟩, ⟨⟨n + k, isD, layer, hlayer', m⟩, rfl⟩, ?_⟩
    unfold sitePos vsub
    cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte, shiftSeq, blockBaseY_shiftSeq] <;>
      ext <;> dsimp <;> ring
  · rintro ⟨_, ⟨⟨n, isD, layer, hlayer, m⟩, rfl⟩, rfl⟩
    have hlayer' : layer < blockH (shiftSeq k ω (n - k)) := by
      simp only [shiftSeq, sub_add_cancel]; exact hlayer
    refine ⟨⟨n - k, isD, layer, hlayer', m⟩, ?_⟩
    unfold sitePos vsub
    cases isD <;>
      simp only [Bool.false_eq_true, ↓reduceIte, shiftSeq, sub_add_cancel, blockBaseY_shiftSeq] <;>
      ext <;> dsimp <;> ring

/-- Horizontal `L`-periodicity of `Sigma7Packing ω`. -/
lemma sigma7Packing_translate_horz (ω : ℤ → Bool) (m₀ : ℤ) :
    translateSet ((m₀ : ℝ) * L, 0) (Sigma7Packing ω) = Sigma7Packing ω := by
  ext p
  simp only [Sigma7Packing, translateSet, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨⟨n, isD, layer, hlayer, m⟩, rfl⟩, rfl⟩
    refine ⟨⟨n, isD, layer, hlayer, m - m₀⟩, ?_⟩
    unfold sitePos vsub
    cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_sub] <;>
      ext <;> dsimp <;> ring
  · rintro ⟨⟨n, isD, layer, hlayer, m⟩, rfl⟩
    refine ⟨sitePos ω ⟨n, isD, layer, hlayer, m + m₀⟩, ⟨⟨n, isD, layer, hlayer, m + m₀⟩, rfl⟩, ?_⟩
    unfold sitePos vsub
    cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add] <;>
      ext <;> dsimp <;> ring

/-- Every `y ∈ ℝ` falls in a unique block `[blockBaseY ω k, blockBaseY ω (k + 1))`. -/
lemma exists_unique_block_of_y (ω : ℤ → Bool) (y : ℝ) :
    ∃! k : ℤ, blockBaseY ω k ≤ y ∧ y < blockBaseY ω (k + 1) := by
  have hex : ∃ k : ℤ, blockBaseY ω k ≤ y ∧ y < blockBaseY ω (k + 1) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (|y| / hA + 1)
    have hK_hi : y < blockBaseY ω (K : ℤ) := by
      have h1 := blockBaseY_add_nat_ge ω 0 K
      simp only [zero_add, blockBaseY_zero, sub_zero] at h1
      have h2 : |y| < (K : ℝ) * hA := by
        have := (div_lt_iff₀ hA_pos).mp (lt_trans (by linarith : |y| / hA < |y| / hA + 1) hK)
        linarith
      linarith [le_abs_self y]
    have hK_lo : blockBaseY ω (-(K : ℤ)) ≤ y := by
      have h1 := blockBaseY_add_nat_ge ω (-(K : ℤ)) K
      simp only [neg_add_cancel, blockBaseY_zero, zero_sub] at h1
      have h2 : |y| < (K : ℝ) * hA := by
        have := (div_lt_iff₀ hA_pos).mp (lt_trans (by linarith : |y| / hA < |y| / hA + 1) hK)
        linarith
      linarith [neg_abs_le y]
    have hwalk : ∀ d : ℕ, ∀ a : ℤ, blockBaseY ω a ≤ y → y < blockBaseY ω (a + d) →
        ∃ k : ℤ, blockBaseY ω k ≤ y ∧ y < blockBaseY ω (k + 1) := by
      intro d
      induction d with
      | zero => intro a ha1 ha2; simp at ha2; linarith
      | succ d ih =>
        intro a ha1 ha2
        by_cases hstep : y < blockBaseY ω (a + 1)
        · exact ⟨a, ha1, hstep⟩
        · push Not at hstep
          have : a + ↑(d + 1) = (a + 1) + ↑d := by push_cast; ring
          rw [this] at ha2
          exact ih (a + 1) hstep ha2
    have hcast : -(K : ℤ) + ↑(2 * K) = (K : ℤ) := by push_cast; ring
    exact hwalk (2 * K) (-(K : ℤ)) hK_lo (by rw [hcast]; exact hK_hi)
  rcases hex with ⟨k, hk1, hk2⟩
  refine ⟨k, ⟨hk1, hk2⟩, fun k' ⟨hk'1, hk'2⟩ => ?_⟩
  by_contra hne
  rcases Int.lt_or_gt_of_ne hne with hlt | hgt
  · have := blockBaseY_mono ω (show k' + 1 ≤ k by omega); linarith
  · have := blockBaseY_mono ω (show k + 1 ≤ k' by omega); linarith

/-- The unique block index `k ∈ ℤ` with `blockBaseY ω k ≤ y < blockBaseY ω (k + 1)`. -/
def blockIdx (ω : ℤ → Bool) (y : ℝ) : ℤ :=
  (exists_unique_block_of_y ω y).choose

lemma blockIdx_spec (ω : ℤ → Bool) (y : ℝ) :
    blockBaseY ω (blockIdx ω y) ≤ y ∧ y < blockBaseY ω (blockIdx ω y + 1) :=
  (exists_unique_block_of_y ω y).choose_spec.1

lemma blockIdx_eq_of_mem {ω : ℤ → Bool} {y : ℝ} {k : ℤ}
    (h1 : blockBaseY ω k ≤ y) (h2 : y < blockBaseY ω (k + 1)) :
    blockIdx ω y = k :=
  ((exists_unique_block_of_y ω y).choose_spec.2 k ⟨h1, h2⟩).symm

/-- Wrap `x + Δx` modulo `L` into `[0, L)`. -/
def wrapX (Δx x : ℝ) : ℝ :=
  x + Δx - (⌊(x + Δx) / L⌋ : ℝ) * L

lemma wrapX_mem_Ico (Δx x : ℝ) : wrapX Δx x ∈ Set.Ico (0 : ℝ) L := by
  unfold wrapX
  have h1 : (⌊(x + Δx) / L⌋ : ℝ) ≤ (x + Δx) / L := Int.floor_le _
  have h2 : (x + Δx) / L < (⌊(x + Δx) / L⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' : (⌊(x + Δx) / L⌋ : ℝ) * L ≤ x + Δx := (le_div_iff₀ L_pos).mp h1
  have h2' : x + Δx < ((⌊(x + Δx) / L⌋ : ℝ) + 1) * L := (div_lt_iff₀ L_pos).mp h2
  exact ⟨by linarith, by linarith⟩

lemma measurable_wrapX (Δx : ℝ) : Measurable (wrapX Δx) := by
  unfold wrapX
  have h1 : Measurable (fun x : ℝ => (x + Δx) / L) := (measurable_id.add measurable_const).div_const L
  have h2 : Measurable (fun x : ℝ => (⌊(x + Δx) / L⌋ : ℝ)) :=
    (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp h1.floor
  exact (measurable_id.add measurable_const).sub (h2.mul measurable_const)

/-- Wrapping modulo `L` preserves 1D Lebesgue measure restricted to `[0, L)`. -/
lemma wrapX_measurePreserving (Δx : ℝ) :
    MeasurePreserving (wrapX Δx) (volume.restrict (Set.Ico (0 : ℝ) L))
      (volume.restrict (Set.Ico (0 : ℝ) L)) where
  measurable := measurable_wrapX Δx
  map_eq := by
    set r : ℝ := Δx - (⌊Δx / L⌋ : ℝ) * L
    have hr_lo : 0 ≤ r := by
      have := (le_div_iff₀ L_pos).mp (Int.floor_le (Δx / L)); linarith
    have hr_hi : r < L := by
      have := (div_lt_iff₀ L_pos).mp (Int.lt_floor_add_one (Δx / L)); linarith
    have hwrap_lo : ∀ x ∈ Set.Ico (0 : ℝ) (L - r), wrapX Δx x = x + r := by
      intro x ⟨hx1, hx2⟩
      unfold wrapX
      have hfl : ⌊(x + Δx) / L⌋ = ⌊Δx / L⌋ := by
        rw [Int.floor_eq_iff]
        have heq : x + Δx = (⌊Δx / L⌋ : ℝ) * L + (x + r) := by unfold r; ring
        rw [heq]
        constructor
        · rw [le_div_iff₀ L_pos]; linarith
        · rw [div_lt_iff₀ L_pos]; linarith
      rw [hfl]; unfold r; ring
    have hwrap_hi : ∀ x ∈ Set.Ico (L - r) L, wrapX Δx x = x + (r - L) := by
      intro x ⟨hx1, hx2⟩
      unfold wrapX
      have hfl : ⌊(x + Δx) / L⌋ = ⌊Δx / L⌋ + 1 := by
        rw [Int.floor_eq_iff]
        have heq : x + Δx = (⌊Δx / L⌋ : ℝ) * L + (x + r) := by unfold r; ring
        rw [heq]; push_cast
        constructor
        · rw [le_div_iff₀ L_pos]; linarith
        · rw [div_lt_iff₀ L_pos]; linarith
      rw [hfl]; push_cast; unfold r; ring
    ext S hS
    rw [Measure.map_apply (measurable_wrapX Δx) hS,
        Measure.restrict_apply ((measurable_wrapX Δx) hS),
        Measure.restrict_apply hS]
    have hsplit_dom : Set.Ico (0 : ℝ) L = Set.Ico 0 (L - r) ∪ Set.Ico (L - r) L :=
      (Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
    have hdisj_dom : Disjoint (Set.Ico (0 : ℝ) (L - r)) (Set.Ico (L - r) L) :=
      Set.disjoint_left.mpr (fun x h1 h2 => not_lt_of_ge h2.1 h1.2)
    have hsplit_img : Set.Ico (0 : ℝ) L = Set.Ico 0 r ∪ Set.Ico r L :=
      (Set.Ico_union_Ico_eq_Ico hr_lo (le_of_lt hr_hi)).symm
    have hdisj_img : Disjoint (Set.Ico (0 : ℝ) r) (Set.Ico r L) :=
      Set.disjoint_left.mpr (fun x h1 h2 => not_lt_of_ge h2.1 h1.2)
    conv_lhs => rw [hsplit_dom]
    rw [Set.inter_union_distrib_left,
        measure_union (hdisj_dom.mono Set.inter_subset_right Set.inter_subset_right)
          (((measurable_wrapX Δx) hS).inter measurableSet_Ico)]
    have hpiece1 : volume (wrapX Δx ⁻¹' S ∩ Set.Ico 0 (L - r)) = volume (S ∩ Set.Ico r L) := by
      have hpre : wrapX Δx ⁻¹' S ∩ Set.Ico 0 (L - r) = (· + r) ⁻¹' (S ∩ Set.Ico r L) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
        constructor
        · rintro ⟨hxS, hx1, hx2⟩
          rw [hwrap_lo x ⟨hx1, hx2⟩] at hxS
          exact ⟨hxS, by linarith, by linarith⟩
        · rintro ⟨hxS, hx1, hx2⟩
          have hxI : x ∈ Set.Ico 0 (L - r) := ⟨by linarith, by linarith⟩
          rw [hwrap_lo x hxI]; exact ⟨hxS, hxI⟩
      rw [hpre, measure_preimage_add_right]
    have hpiece2 : volume (wrapX Δx ⁻¹' S ∩ Set.Ico (L - r) L) = volume (S ∩ Set.Ico 0 r) := by
      have hpre : wrapX Δx ⁻¹' S ∩ Set.Ico (L - r) L = (· + (r - L)) ⁻¹' (S ∩ Set.Ico 0 r) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
        constructor
        · rintro ⟨hxS, hx1, hx2⟩
          rw [hwrap_hi x ⟨hx1, hx2⟩] at hxS
          exact ⟨hxS, by linarith, by linarith⟩
        · rintro ⟨hxS, hx1, hx2⟩
          have hxI : x ∈ Set.Ico (L - r) L := ⟨by linarith, by linarith⟩
          rw [hwrap_hi x hxI]; exact ⟨hxS, hxI⟩
      rw [hpre, measure_preimage_add_right]
    rw [hpiece1, hpiece2, add_comm,
        ← measure_union (hdisj_img.mono Set.inter_subset_right Set.inter_subset_right)
          (hS.inter measurableSet_Ico),
        ← Set.inter_union_distrib_left, ← hsplit_img]

/-- Horizontal translation map on `StatSample`. -/
def horizShift (Δx : ℝ) (z : StatSample) : StatSample :=
  (z.1, wrapX Δx z.2.1, z.2.2)

/-- Vertical Palm-renewal shift map on `StatSample`. -/
def vertShift (Δy : ℝ) (z : StatSample) : StatSample :=
  let k := blockIdx z.1 (z.2.2 + Δy)
  (shiftSeq k z.1, z.2.1, z.2.2 + Δy - blockBaseY z.1 k)

/-- Combined 2D translation flow on `StatSample`:
`statPacking (statShift v z) = translateSet v (statPacking z)`. -/
def statShift (v : Vec2) (z : StatSample) : StatSample :=
  horizShift v.1 (vertShift v.2 z)

/-- Measurability of `ω ↦ blockBaseY ω k` for every fixed `k : ℤ`. -/
lemma measurable_blockBaseY (k : ℤ) : Measurable (fun ω : ℤ → Bool => blockBaseY ω k) := by
  induction k using Int.induction_on with
  | zero =>
    simp [blockBaseY_zero]
  | succ m ih =>
    have hfun : (fun ω : ℤ → Bool => blockBaseY ω ((m : ℤ) + 1)) =
        fun ω => blockBaseY ω (m : ℤ) + blockHeight (ω (m : ℤ)) := by
      ext ω; exact blockBaseY_succ ω (m : ℤ)
    rw [hfun]
    have hbh : Measurable (fun ω : ℤ → Bool => blockHeight (ω (m : ℤ))) :=
      measurable_of_countable blockHeight |>.comp (measurable_pi_apply (m : ℤ))
    exact ih.add hbh
  | pred m ih =>
    have hfun : (fun ω : ℤ → Bool => blockBaseY ω (-(m : ℤ) - 1)) =
        fun ω => blockBaseY ω (-(m : ℤ)) - blockHeight (ω (-(m : ℤ) - 1)) := by
      ext ω; exact blockBaseY_pred ω (-(m : ℤ))
    rw [hfun]
    have hbh : Measurable (fun ω : ℤ → Bool => blockHeight (ω (-(m : ℤ) - 1))) :=
      measurable_of_countable blockHeight |>.comp (measurable_pi_apply (-(m : ℤ) - 1))
    exact ih.sub hbh

/-- Piece `k` of the fixed-index vertical shift map `ψ_k`. -/
private def vertShiftPiece (Δy : ℝ) (k : ℤ) (z : StatSample) : StatSample :=
  (shiftSeq k z.1, z.2.1, z.2.2 + Δy - blockBaseY z.1 k)

private lemma measurable_vertShiftPiece (Δy : ℝ) (k : ℤ) :
    Measurable (vertShiftPiece Δy k) := by
  unfold vertShiftPiece
  refine ((measurable_shiftSeq k).comp measurable_fst).prodMk ?_
  refine (measurable_fst.comp measurable_snd).prodMk ?_
  exact ((measurable_snd.comp measurable_snd).add measurable_const).sub
    ((measurable_blockBaseY k).comp measurable_fst)

private lemma vertShiftPiece_measurePreserving (Δy : ℝ) (k : ℤ) :
    MeasurePreserving (vertShiftPiece Δy k) statAmbientMeasure statAmbientMeasure := by
  -- Factor `vertShiftPiece Δy k = (shiftSeq k × id) ∘ (ω, x₀, y₀ ↦ (ω, x₀, y₀ + (Δy - Y_k(ω))))`
  let f1 : StatSample → StatSample := fun z => (z.1, z.2.1, z.2.2 + (Δy - blockBaseY z.1 k))
  let f2 : StatSample → StatSample := fun z => (shiftSeq k z.1, z.2.1, z.2.2)
  have hcomp : vertShiftPiece Δy k = f2 ∘ f1 := by
    ext ⟨ω, x0, y0⟩ <;> simp [vertShiftPiece, f1, f2, add_sub_assoc]
  have hf1_meas : Measurable f1 := by
    refine measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ?_)
    exact (measurable_snd.comp measurable_snd).add
      (measurable_const.sub ((measurable_blockBaseY k).comp measurable_fst))
  have hf1_mp : MeasurePreserving f1 statAmbientMeasure statAmbientMeasure := by
    refine ⟨hf1_meas, ?_⟩
    ext S hS
    rw [Measure.map_apply hf1_meas hS]
    unfold statAmbientMeasure
    rw [Measure.prod_apply (hf1_meas hS), Measure.prod_apply hS]
    refine lintegral_congr (fun ω => ?_)
    have hpre : Prod.mk ω ⁻¹' (f1 ⁻¹' S) =
        (fun p : ℝ × ℝ => (p.1, p.2 + (Δy - blockBaseY ω k))) ⁻¹' (Prod.mk ω ⁻¹' S) := by
      ext ⟨x0, y0⟩; rfl
    rw [hpre]
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 + (Δy - blockBaseY ω k)))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (Δy - blockBaseY ω k))
    exact hmp.measure_preimage (hS.preimage (measurable_prodMk_left)).nullMeasurableSet
  have hf2_mp : MeasurePreserving f2 statAmbientMeasure statAmbientMeasure := by
    unfold statAmbientMeasure
    exact (iidSeqMeasure_shift_measurePreserving k).prod (MeasurePreserving.id (volume.prod volume))
  rw [hcomp]
  exact hf2_mp.comp hf1_mp

private lemma measurable_vertShift (Δy : ℝ) : Measurable (vertShift Δy) := by
  intro S hS
  have hunion : vertShift Δy ⁻¹' S =
      ⋃ k : ℤ, ({z : StatSample | blockBaseY z.1 k ≤ z.2.2 + Δy ∧ z.2.2 + Δy < blockBaseY z.1 (k + 1)} ∩
                vertShiftPiece Δy k ⁻¹' S) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hz
      refine ⟨blockIdx z.1 (z.2.2 + Δy), blockIdx_spec z.1 (z.2.2 + Δy), ?_⟩
      exact hz
    · rintro ⟨k, ⟨h1, h2⟩, hz⟩
      have hk : blockIdx z.1 (z.2.2 + Δy) = k := blockIdx_eq_of_mem h1 h2
      simpa [vertShift, vertShiftPiece, hk] using hz
  rw [hunion]
  refine MeasurableSet.iUnion (fun k => ?_)
  have hAk : MeasurableSet {z : StatSample | blockBaseY z.1 k ≤ z.2.2 + Δy ∧ z.2.2 + Δy < blockBaseY z.1 (k + 1)} :=
    (measurableSet_le ((measurable_blockBaseY k).comp measurable_fst)
      ((measurable_snd.comp measurable_snd).add measurable_const)).inter
    (measurableSet_lt ((measurable_snd.comp measurable_snd).add measurable_const)
      ((measurable_blockBaseY (k + 1)).comp measurable_fst))
  exact hAk.inter (measurable_vertShiftPiece Δy k hS)

/-- Vertical Palm-renewal shift preserves `statRawMeasure`. -/
lemma vertShift_measurePreserving_raw (Δy : ℝ) :
    MeasurePreserving (vertShift Δy) statRawMeasure statRawMeasure where
  measurable := measurable_vertShift Δy
  map_eq := by
    ext S hS
    unfold statRawMeasure
    rw [Measure.map_apply (measurable_vertShift Δy) hS,
        Measure.restrict_apply (measurable_vertShift Δy hS),
        Measure.restrict_apply hS]
    let A : ℤ → Set StatSample := fun k =>
      statDomain ∩ {z : StatSample | blockBaseY z.1 k ≤ z.2.2 + Δy ∧ z.2.2 + Δy < blockBaseY z.1 (k + 1)}
    let B : ℤ → Set StatSample := fun k =>
      statDomain ∩ {z : StatSample | blockBaseY z.1 (-k) ≤ z.2.2 - Δy ∧ z.2.2 - Δy < blockBaseY z.1 (-k + 1)}
    have hA_meas : ∀ k : ℤ, MeasurableSet (A k) := fun k =>
      measurableSet_statDomain.inter
        ((measurableSet_le ((measurable_blockBaseY k).comp measurable_fst)
            ((measurable_snd.comp measurable_snd).add measurable_const)).inter
         (measurableSet_lt ((measurable_snd.comp measurable_snd).add measurable_const)
            ((measurable_blockBaseY (k + 1)).comp measurable_fst)))
    have hB_meas : ∀ k : ℤ, MeasurableSet (B k) := fun k =>
      measurableSet_statDomain.inter
        ((measurableSet_le ((measurable_blockBaseY (-k)).comp measurable_fst)
            ((measurable_snd.comp measurable_snd).sub measurable_const)).inter
         (measurableSet_lt ((measurable_snd.comp measurable_snd).sub measurable_const)
            ((measurable_blockBaseY (-k + 1)).comp measurable_fst)))
    have hA_union : (⋃ k : ℤ, A k) = statDomain := by
      ext z; simp only [A, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hz, _⟩ => hz, fun hz => ⟨blockIdx z.1 (z.2.2 + Δy), hz, blockIdx_spec z.1 (z.2.2 + Δy)⟩⟩
    have hB_union : (⋃ k : ℤ, B k) = statDomain := by
      ext z; simp only [B, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hz, _⟩ => hz,
        fun hz => ⟨-(blockIdx z.1 (z.2.2 - Δy)), hz, by simpa using blockIdx_spec z.1 (z.2.2 - Δy)⟩⟩
    have hA_disj : Pairwise (Function.onFun Disjoint A) := by
      intro k₁ k₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro z ⟨_, h1a, h1b⟩ ⟨_, h2a, h2b⟩
      exact hne ((blockIdx_eq_of_mem h1a h1b).symm.trans (blockIdx_eq_of_mem h2a h2b))
    have hB_disj : Pairwise (Function.onFun Disjoint B) := by
      intro k₁ k₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro z ⟨_, h1a, h1b⟩ ⟨_, h2a, h2b⟩
      have heq : -k₁ = -k₂ := (blockIdx_eq_of_mem h1a h1b).symm.trans (blockIdx_eq_of_mem h2a h2b)
      exact hne (neg_injective heq)
    have hpre_piece : ∀ k : ℤ,
        vertShift Δy ⁻¹' S ∩ A k = vertShiftPiece Δy k ⁻¹' (S ∩ B k) := by
      intro k
      ext ⟨ω, x0, y0⟩
      simp only [A, B, statDomain, vertShift, vertShiftPiece, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hS_in, ⟨hx1, hx2, hy1, hy2⟩, hk1, hk2⟩
        have hk : blockIdx ω (y0 + Δy) = k := blockIdx_eq_of_mem hk1 hk2
        rw [hk] at hS_in
        refine ⟨hS_in, ⟨hx1, hx2, by linarith, ?_⟩, ?_, ?_⟩
        · have hsucc := blockBaseY_succ ω k
          simp only [shiftSeq, zero_add]; linarith
        · rw [blockBaseY_shiftSeq ω k (-k), neg_add_cancel, blockBaseY_zero]; linarith
        · rw [blockBaseY_shiftSeq ω k (-k + 1), show -k + 1 + k = 1 by ring,
              show (1 : ℤ) = 0 + 1 by rfl, blockBaseY_succ, blockBaseY_zero]
          linarith
      · rintro ⟨hS_in, ⟨hx1, hx2, hy1', hy2'⟩, hbk1, hbk2⟩
        rw [blockBaseY_shiftSeq ω k (-k), neg_add_cancel, blockBaseY_zero] at hbk1
        rw [blockBaseY_shiftSeq ω k (-k + 1), show -k + 1 + k = 1 by ring,
            show (1 : ℤ) = 0 + 1 by rfl, blockBaseY_succ, blockBaseY_zero] at hbk2
        simp only [shiftSeq, zero_add] at hy2'
        have hk1 : blockBaseY ω k ≤ y0 + Δy := by linarith
        have hk2 : y0 + Δy < blockBaseY ω (k + 1) := by
          rw [blockBaseY_succ]; linarith
        have hk : blockIdx ω (y0 + Δy) = k := blockIdx_eq_of_mem hk1 hk2
        refine ⟨?_, ⟨hx1, hx2, by linarith, by linarith⟩, hk1, hk2⟩
        rwa [hk]
    calc statAmbientMeasure (vertShift Δy ⁻¹' S ∩ statDomain)
        = statAmbientMeasure (⋃ k : ℤ, (vertShift Δy ⁻¹' S ∩ A k)) := by
            rw [← Set.inter_iUnion, hA_union]
      _ = ∑' k : ℤ, statAmbientMeasure (vertShift Δy ⁻¹' S ∩ A k) :=
            measure_iUnion (fun k₁ k₂ hne => (hA_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
              (fun k => (measurable_vertShift Δy hS).inter (hA_meas k))
      _ = ∑' k : ℤ, statAmbientMeasure (vertShiftPiece Δy k ⁻¹' (S ∩ B k)) := by
            congr 1; ext k; rw [hpre_piece k]
      _ = ∑' k : ℤ, statAmbientMeasure (S ∩ B k) := by
            congr 1; ext k
            exact (vertShiftPiece_measurePreserving Δy k).measure_preimage
              (hS.inter (hB_meas k)).nullMeasurableSet
      _ = statAmbientMeasure (⋃ k : ℤ, (S ∩ B k)) :=
            (measure_iUnion (fun k₁ k₂ hne => (hB_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
              (fun k => hS.inter (hB_meas k))).symm
      _ = statAmbientMeasure (S ∩ statDomain) := by
            rw [← Set.inter_iUnion, hB_union]

/-- Horizontal wrap shift preserves `statRawMeasure`. -/
lemma horizShift_measurePreserving_raw (Δx : ℝ) :
    MeasurePreserving (horizShift Δx) statRawMeasure statRawMeasure where
  measurable := by
    unfold horizShift
    exact measurable_fst.prodMk
      (((measurable_wrapX Δx).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  map_eq := by
    have hmeas : Measurable (horizShift Δx) :=
      measurable_fst.prodMk
        (((measurable_wrapX Δx).comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    ext S hS
    unfold statRawMeasure
    rw [Measure.map_apply hmeas hS, Measure.restrict_apply (hmeas hS), Measure.restrict_apply hS]
    unfold statAmbientMeasure
    rw [Measure.prod_apply ((hmeas hS).inter measurableSet_statDomain),
        Measure.prod_apply (hS.inter measurableSet_statDomain)]
    refine lintegral_congr (fun ω => ?_)
    have hsec_lhs : Prod.mk ω ⁻¹' (horizShift Δx ⁻¹' S ∩ statDomain) =
        (Prod.map (wrapX Δx) id) ⁻¹' (Prod.mk ω ⁻¹' S) ∩
          (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) (blockHeight (ω 0))) := by
      ext ⟨x0, y0⟩
      simp [horizShift, statDomain, Set.mem_Ico, and_assoc]
    have hsec_rhs : Prod.mk ω ⁻¹' (S ∩ statDomain) =
        (Prod.mk ω ⁻¹' S) ∩ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) (blockHeight (ω 0))) := by
      ext ⟨x0, y0⟩
      simp [statDomain, Set.mem_Ico, and_assoc]
    rw [hsec_lhs, hsec_rhs]
    have hmp : MeasurePreserving (Prod.map (wrapX Δx) id)
        ((volume.restrict (Set.Ico (0 : ℝ) L)).prod (volume.restrict (Set.Ico (0 : ℝ) (blockHeight (ω 0)))))
        ((volume.restrict (Set.Ico (0 : ℝ) L)).prod (volume.restrict (Set.Ico (0 : ℝ) (blockHeight (ω 0))))) :=
      (wrapX_measurePreserving Δx).prod (MeasurePreserving.id _)
    have hSω : MeasurableSet (Prod.mk ω ⁻¹' S) := hS.preimage measurable_prodMk_left
    have hres : (volume.restrict (Set.Ico (0 : ℝ) L)).prod
        (volume.restrict (Set.Ico (0 : ℝ) (blockHeight (ω 0)))) =
        (volume.prod volume).restrict (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) (blockHeight (ω 0))) :=
      Measure.prod_restrict _ _
    have heq := hmp.measure_preimage hSω.nullMeasurableSet
    rw [hres, Measure.restrict_apply (hmp.measurable hSω), Measure.restrict_apply hSω] at heq
    exact heq

/-- **Exact 2D stationarity of `statMeasure`**: for every translation `v ∈ ℝ²`,
`statShift v` is a measure-preserving transformation of `statMeasure`. -/
theorem statMeasure_shift_measurePreserving (v : Vec2) :
    MeasurePreserving (statShift v) statMeasure statMeasure := by
  have hraw : MeasurePreserving (statShift v) statRawMeasure statRawMeasure :=
    (horizShift_measurePreserving_raw v.1).comp (vertShift_measurePreserving_raw v.2)
  refine ⟨hraw.measurable, ?_⟩
  ext S hS
  unfold statMeasure
  rw [Measure.map_apply hraw.measurable hS, smul_apply, smul_apply,
      ← Measure.map_apply hraw.measurable hS, hraw.map_eq]

/-- **Exact equivariance**: `statShift v` translates the random packing by `-v`. -/
theorem statPacking_shift (v : Vec2) (z : StatSample) :
    statPacking (statShift v z) = translateSet v (statPacking z) := by
  rcases z with ⟨ω, x0, y0⟩
  unfold statPacking statShift horizShift vertShift
  dsimp only
  set k := blockIdx ω (y0 + v.2)
  rw [sigma7Packing_shiftSeq ω k, translateSet_vadd, translateSet_vadd]
  have h1 : vadd (wrapX v.1 x0, y0 + v.2 - blockBaseY ω k) (0, blockBaseY ω k) =
      vadd (vadd (v.1, v.2) (x0, y0)) (-((⌊(x0 + v.1) / L⌋ : ℝ) * L), 0) := by
    unfold wrapX vadd; ext <;> dsimp <;> ring
  rw [h1, ← translateSet_vadd,
      show (-((⌊(x0 + v.1) / L⌋ : ℝ) * L)) = ((-⌊(x0 + v.1) / L⌋ : ℤ) : ℝ) * L by push_cast; ring,
      sigma7Packing_translate_horz]

/-- **Translation invariance of ball counts**: for every `v ∈ ℝ²` and `R ≥ 0`,
`ballCount (statPacking z) v R = ballCount (statPacking (statShift v z)) (0, 0) R`. -/
lemma ballCount_statPacking_shift (v : Vec2) (R : ℝ) (z : StatSample) :
    ballCount (statPacking z) v R = ballCount (statPacking (statShift v z)) (0, 0) R := by
  rw [statPacking_shift v z]
  unfold ballCount ballSet translateSet closedDisk
  have hbij : ((fun p => vsub p v) '' statPacking z) ∩ {p | distSq p (0, 0) ≤ R ^ 2} =
      (fun p => vsub p v) '' (statPacking z ∩ {p | distSq p v ≤ R ^ 2}) := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hd⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      have : distSq (vsub p v) (0, 0) = distSq p v := by unfold distSq normSq dot vsub; ring
      rwa [← this]
    · rintro ⟨p, ⟨hp, hd⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      have : distSq (vsub p v) (0, 0) = distSq p v := by unfold distSq normSq dot vsub; ring
      rwa [this]
  rw [hbij, Set.ncard_image_of_injective _ (vsub_injective_left v)]

/-- Measurability of `z ↦ (ballCount (statPacking z) (0, 0) R : ℝ)` on `StatSample`. -/
lemma measurable_statBallCount_zero (R : ℝ) :
    Measurable (fun z : StatSample => (ballCount (statPacking z) (0, 0) R : ℝ)) := by
  let siteIdx := ℤ × Bool × Fin 9 × ℤ
  let posFn : siteIdx → StatSample → Vec2 := fun ⟨n, isD, k, m⟩ z =>
    if isD then
      ((m : ℝ) * L + (((blockH (z.1 n) - 1 : ℕ) : ℝ) - (k.val : ℝ)) * dx1 + L / 2,
        blockBaseY z.1 n + slabSpan (blockH (z.1 n)) + (k.val : ℝ) * dy1)
    else
      ((m : ℝ) * L + (k.val : ℝ) * dx1,
        blockBaseY z.1 n + (k.val : ℝ) * dy1)
  let ind : siteIdx → StatSample → ℝ≥0∞ := fun s z =>
    if h : s.2.2.1.val < blockH (z.1 s.1) then
      if distSq (vsub (sitePos z.1 ⟨s.1, s.2.1, s.2.2.1.val, h, s.2.2.2⟩) (z.2.1, z.2.2)) (0, 0) ≤ R ^ 2
      then 1 else 0
    else 0
  have hind_meas : ∀ s : siteIdx, Measurable (ind s) := by
    rintro ⟨n, isD, k, m⟩
    have hcond : MeasurableSet {z : StatSample | k.val < blockH (z.1 n)} := by
      have hpre : {z : StatSample | k.val < blockH (z.1 n)} =
          ((fun b : Bool => decide (k.val < blockH b)) ∘ (fun z : StatSample => z.1 n)) ⁻¹' {true} := by
        ext z; simp
      rw [hpre]
      exact ((measurable_of_countable (fun b : Bool => decide (k.val < blockH b))).comp
        ((measurable_pi_apply n).comp measurable_fst)) (measurableSet_singleton true)
    have hpos_meas : Measurable (posFn ⟨n, isD, k, m⟩) := by
      dsimp only [posFn]
      have hbh1 : Measurable (fun z : StatSample => (((blockH (z.1 n) - 1 : ℕ) : ℝ))) :=
        (measurable_of_countable (fun b : Bool => ((blockH b - 1 : ℕ) : ℝ))).comp
          ((measurable_pi_apply n).comp measurable_fst)
      have hss : Measurable (fun z : StatSample => slabSpan (blockH (z.1 n))) :=
        (measurable_of_countable (fun b : Bool => slabSpan (blockH b))).comp
          ((measurable_pi_apply n).comp measurable_fst)
      have hY : Measurable (fun z : StatSample => blockBaseY z.1 n) :=
        (measurable_blockBaseY n).comp measurable_fst
      cases isD
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact measurable_const.prodMk (hY.add measurable_const)
      · simp only [↓reduceIte]
        exact ((measurable_const.add ((hbh1.sub measurable_const).mul measurable_const)).add measurable_const).prodMk
          ((hY.add hss).add measurable_const)
    have hdist_meas : Measurable (fun z : StatSample =>
        distSq (vsub (posFn ⟨n, isD, k, m⟩ z) (z.2.1, z.2.2)) (0, 0)) := by
      unfold distSq normSq dot vsub
      have hx : Measurable (fun z : StatSample => (posFn ⟨n, isD, k, m⟩ z).1 - z.2.1 - 0) :=
        ((measurable_fst.comp hpos_meas).sub (measurable_fst.comp measurable_snd)).sub measurable_const
      have hy : Measurable (fun z : StatSample => (posFn ⟨n, isD, k, m⟩ z).2 - z.2.2 - 0) :=
        ((measurable_snd.comp hpos_meas).sub (measurable_snd.comp measurable_snd)).sub measurable_const
      exact (hx.mul hx).add (hy.mul hy)
    have hdist_set : MeasurableSet
        {z : StatSample | distSq (vsub (posFn ⟨n, isD, k, m⟩ z) (z.2.1, z.2.2)) (0, 0) ≤ R ^ 2} :=
      measurableSet_le hdist_meas measurable_const
    have heq_ind : ind ⟨n, isD, k, m⟩ =
        fun z => if z ∈ {z : StatSample | k.val < blockH (z.1 n)} ∩
                      {z : StatSample | distSq (vsub (posFn ⟨n, isD, k, m⟩ z) (z.2.1, z.2.2)) (0, 0) ≤ R ^ 2}
                 then (1 : ℝ≥0∞) else 0 := by
      ext z
      simp only [ind, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases hk : k.val < blockH (z.1 n)
      · have hpeq : sitePos z.1 ⟨n, isD, k.val, hk, m⟩ = posFn ⟨n, isD, k, m⟩ z := by
          unfold sitePos; dsimp only [posFn]
          cases isD
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte]; apply Prod.ext <;> dsimp; ring
        simp only [hk, ↓reduceDIte, hpeq, true_and]
      · simp only [hk, ↓reduceDIte, false_and, ↓reduceIte]
    rw [heq_ind]
    exact Measurable.ite (hcond.inter hdist_set) measurable_const measurable_const
  have hsum_eq : (fun z : StatSample => (ballCount (statPacking z) (0, 0) R : ℝ)) =
      fun z => (∑' s : siteIdx, ind s z).toReal := by
    ext z
    set A : Set siteIdx := {s | ind s z = 1}
    let toPt : siteIdx → Vec2 := fun s =>
      if h : s.2.2.1.val < blockH (z.1 s.1) then
        vsub (sitePos z.1 ⟨s.1, s.2.1, s.2.2.1.val, h, s.2.2.2⟩) (z.2.1, z.2.2)
      else (0, 0)
    have hA_fin : A.Finite := by
      obtain ⟨B, hB, _⟩ := uniform_box_bound z.1 (max |z.2.1| |z.2.2|) |R|
        (le_trans (abs_nonneg _) (le_max_left _ _)) (abs_nonneg R)
      let F : Finset siteIdx :=
        Finset.Ico (-(B : ℤ)) (B : ℤ) ×ˢ (Finset.univ : Finset Bool) ×ˢ
        (Finset.univ : Finset (Fin 9)) ×ˢ Finset.Ico (-(B : ℤ)) (B : ℤ)
      refine F.finite_toSet.subset ?_
      rintro ⟨n, isD, k, m⟩ hs
      simp only [A, Set.mem_ofPred_eq, ind] at hs
      by_cases hk : k.val < blockH (z.1 n)
      · simp only [hk, ↓reduceDIte] at hs
        by_cases hd : distSq (vsub (sitePos z.1 ⟨n, isD, k.val, hk, m⟩) (z.2.1, z.2.2)) (0, 0) ≤ R ^ 2
        · have hd' : distSq (sitePos z.1 ⟨n, isD, k.val, hk, m⟩) (z.2.1, z.2.2) ≤ |R| ^ 2 := by
            have h1 : distSq (sitePos z.1 ⟨n, isD, k.val, hk, m⟩) (z.2.1, z.2.2) =
                distSq (vsub (sitePos z.1 ⟨n, isD, k.val, hk, m⟩) (z.2.1, z.2.2)) (0, 0) := by
              unfold distSq normSq dot vsub; ring
            rw [sq_abs]; linarith
          have hb := hB (z.2.1, z.2.2) (le_max_left _ _) (le_max_right _ _) ⟨n, isD, k.val, hk, m⟩ hd'
          show (n, isD, k, m) ∈ Finset.Ico (-(B : ℤ)) (B : ℤ) ×ˢ (Finset.univ : Finset Bool) ×ˢ
            (Finset.univ : Finset (Fin 9)) ×ˢ Finset.Ico (-(B : ℤ)) (B : ℤ)
          simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_univ, true_and]
          exact ⟨⟨hb.1, hb.2.1⟩, hb.2.2.1, hb.2.2.2⟩
        · simp only [hd, ↓reduceIte] at hs; norm_num at hs
      · simp only [hk, ↓reduceDIte] at hs; norm_num at hs
    have himg : ballSet (statPacking z) (0, 0) R = toPt '' A := by
      ext p
      simp only [ballSet, statPacking, translateSet, Sigma7Packing, closedDisk, Set.mem_inter_iff,
        Set.mem_image, Set.mem_range, Set.mem_ofPred_eq, A, ind, toPt]
      constructor
      · rintro ⟨⟨_, ⟨⟨n, isD, k, hk, m⟩, rfl⟩, rfl⟩, hd⟩
        have hk9 : k < 9 := lt_of_lt_of_le hk (blockH_le_nine _)
        refine ⟨⟨n, isD, ⟨k, hk9⟩, m⟩, ?_, ?_⟩
        · simp only [hk, ↓reduceDIte, hd, ↓reduceIte]
        · simp only [hk, ↓reduceDIte]
      · rintro ⟨⟨n, isD, k, m⟩, hs, rfl⟩
        by_cases hk : k.val < blockH (z.1 n)
        · simp only [hk, ↓reduceDIte] at hs ⊢
          by_cases hd : distSq (vsub (sitePos z.1 ⟨n, isD, k.val, hk, m⟩) (z.2.1, z.2.2)) (0, 0) ≤ R ^ 2
          · exact ⟨⟨sitePos z.1 ⟨n, isD, k.val, hk, m⟩, ⟨⟨n, isD, k.val, hk, m⟩, rfl⟩, rfl⟩, hd⟩
          · simp only [hd, ↓reduceIte] at hs; norm_num at hs
        · simp only [hk, ↓reduceDIte] at hs; norm_num at hs
    have hinj : Set.InjOn toPt A := by
      rintro ⟨n₁, isD₁, k₁, m₁⟩ hs₁ ⟨n₂, isD₂, k₂, m₂⟩ hs₂ heq
      simp only [A, Set.mem_ofPred_eq, ind] at hs₁ hs₂
      have hk₁ : k₁.val < blockH (z.1 n₁) := by
        by_contra hc; simp only [hc, ↓reduceDIte] at hs₁; norm_num at hs₁
      have hk₂ : k₂.val < blockH (z.1 n₂) := by
        by_contra hc; simp only [hc, ↓reduceDIte] at hs₂; norm_num at hs₂
      simp only [toPt, hk₁, hk₂, ↓reduceDIte] at heq
      have hsite := sitePos_injective z.1 (vsub_injective_left (z.2.1, z.2.2) heq)
      have hn : n₁ = n₂ := congrArg Site.blk hsite
      have hd : isD₁ = isD₂ := congrArg Site.isD hsite
      have hk : k₁.val = k₂.val := congrArg Site.layer hsite
      have hm : m₁ = m₂ := congrArg Site.horz hsite
      subst hn; subst hd; subst hm
      have hkf : k₁ = k₂ := Fin.ext hk
      subst hkf; rfl
    have hcard : ballCount (statPacking z) (0, 0) R = A.ncard := by
      unfold ballCount
      rw [himg, hinj.ncard_image]
    have htsum : ∑' s : siteIdx, ind s z = (hA_fin.toFinset.card : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := hA_fin.toFinset)]
      · have h1 : ∀ s ∈ hA_fin.toFinset, ind s z = 1 := fun s hs => (hA_fin.mem_toFinset.mp hs)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      · intro s hs
        have hnot : ind s z ≠ 1 := fun h1 => hs (hA_fin.mem_toFinset.mpr h1)
        rcases s with ⟨n, isD, k, m⟩
        dsimp only [ind] at hnot ⊢
        by_cases hk : k.val < blockH (z.1 n)
        · simp only [hk, ↓reduceDIte] at hnot ⊢
          by_cases hd : distSq (vsub (sitePos z.1 ⟨n, isD, k.val, hk, m⟩) (z.2.1, z.2.2)) (0, 0) ≤ R ^ 2
          · simp only [hd, ↓reduceIte] at hnot; exact absurd rfl hnot
          · simp only [hd, ↓reduceIte]
        · simp only [hk, ↓reduceDIte]
    rw [hcard, htsum, ENNReal.toReal_natCast, Set.ncard_eq_toFinset_card A hA_fin]
  rw [hsum_eq]
  exact ENNReal.measurable_toReal.comp (Measurable.tsum hind_meas)

/-- **Stationarity of ball-count distributions**: for every `v ∈ ℝ²` and `R ≥ 0`,
`N_Φ(B(v, R))` has the exact same distribution under `statMeasure` as `N_Φ(B(0, R))`. -/
theorem statMeasure_map_ballCount (v : Vec2) (R : ℝ) :
    statMeasure.map (fun z => (ballCount (statPacking z) v R : ℝ)) =
    statMeasure.map (fun z => (ballCount (statPacking z) (0, 0) R : ℝ)) := by
  have hfun : (fun z => (ballCount (statPacking z) v R : ℝ)) =
      (fun z => (ballCount (statPacking z) (0, 0) R : ℝ)) ∘ statShift v := by
    ext z; exact congrArg Nat.cast (ballCount_statPacking_shift v R z)
  rw [hfun]
  have hmp := statMeasure_shift_measurePreserving v
  rw [← Measure.map_map (measurable_statBallCount_zero R) hmp.measurable, hmp.map_eq]

/-! ### 4. Shifted horizontal chord average, finite-window reduction, and exact intensity -/

/-- Uniform finite block window radius `M'(R) = ⌈(R + hB) / hA⌉ + 4` covering `B((x₀, y₀), R)`
for every `y₀ ∈ [0, hB]`. -/
def statWindowBlocks (R : ℝ) : ℕ :=
  Nat.ceil ((R + hB) / hA) + 4

lemma statWindowBlocks_y_hi (ω : ℤ → Bool) (R y0 : ℝ) (_hR : 0 ≤ R) (hy0 : y0 ≤ hB)
    (M : ℕ) (hM : statWindowBlocks R ≤ M) :
    y0 + R < blockBaseY ω (M : ℤ) := by
  have h1 := blockBaseY_add_nat_ge ω 0 M
  simp only [zero_add, blockBaseY_zero, sub_zero] at h1
  have h2 : (Nat.ceil ((R + hB) / hA) : ℝ) + 4 ≤ (M : ℝ) := by exact_mod_cast hM
  have h3 : (R + hB) / hA ≤ (Nat.ceil ((R + hB) / hA) : ℝ) := Nat.le_ceil _
  have h4 : R + hB < (M : ℝ) * hA := (div_lt_iff₀ hA_pos).mp (by linarith)
  linarith

lemma statWindowBlocks_y_lo (ω : ℤ → Bool) (R y0 : ℝ) (_hR : 0 ≤ R) (hy0 : 0 ≤ y0)
    (M : ℕ) (hM : statWindowBlocks R ≤ M) :
    blockBaseY ω (-(M : ℤ)) < y0 - R := by
  have h1 := blockBaseY_add_nat_ge ω (-(M : ℤ)) M
  simp only [neg_add_cancel, blockBaseY_zero, zero_sub] at h1
  have h2 : (Nat.ceil ((R + hB) / hA) : ℝ) + 4 ≤ (M : ℝ) := by exact_mod_cast hM
  have h3 : (R + hB) / hA ≤ (Nat.ceil ((R + hB) / hA) : ℝ) := Nat.le_ceil _
  have h4 : R + hB < (M : ℝ) * hA := (div_lt_iff₀ hA_pos).mp (by linarith)
  linarith [hB_pos]

/-- Helper: `ballCount (statPacking (ω, x₀, y₀)) (0, 0) R = ballCount (Sigma7Packing ω) (x₀, y₀) R`. -/
lemma ballCount_statPacking_eq (ω : ℤ → Bool) (x0 y0 R : ℝ) :
    ballCount (statPacking (ω, x0, y0)) (0, 0) R = ballCount (Sigma7Packing ω) (x0, y0) R := by
  unfold ballCount ballSet statPacking translateSet closedDisk
  have hbij : ((fun p => vsub p (x0, y0)) '' Sigma7Packing ω) ∩ {p | distSq p (0, 0) ≤ R ^ 2} =
      (fun p => vsub p (x0, y0)) '' (Sigma7Packing ω ∩ {p | distSq p (x0, y0) ≤ R ^ 2}) := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hd⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      have : distSq (vsub p (x0, y0)) (0, 0) = distSq p (x0, y0) := by
        unfold distSq normSq dot vsub; ring
      rwa [← this]
    · rintro ⟨p, ⟨hp, hd⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      have : distSq (vsub p (x0, y0)) (0, 0) = distSq p (x0, y0) := by
        unfold distSq normSq dot vsub; ring
      rwa [this]
  rw [hbij, Set.ncard_image_of_injective _ (vsub_injective_left (x0, y0))]

/-- Horizontal-phase average of `ballCount (Sigma7Packing ω) (x₀, y₀) R` over `x₀ ∈ [0, L)`. -/
def horizAvgBallCountAt (ω : ℤ → Bool) (y0 R : ℝ) : ℝ :=
  (1 / L) * ∫ x0 in Set.Ico 0 L, (ballCount (Sigma7Packing ω) (x0, y0) R : ℝ)

/-- Shifted block chord sum at vertical center `y₀`. -/
def blockChordSumAt (ω : ℤ → Bool) (y0 R : ℝ) (n : ℤ) : ℝ :=
  ((blockCellSites ω n 0).map (fun i => chordLen R ((sitePos ω i).2 - y0))).sum

/-- Uniform finite-box representation of `ballCount (Sigma7Packing ω) (x₀, y₀) R` for all
`x₀ ∈ [0, L)`, `y₀ ∈ [0, hB]`, and `M ≥ statWindowBlocks R`. -/
lemma ballCount_eq_triple_sum_at (ω : ℤ → Bool) (y0 R : ℝ) (hR : 0 ≤ R)
    (hy0_lo : 0 ≤ y0) (hy0_hi : y0 ≤ hB) (M : ℕ) (hM : statWindowBlocks R ≤ M) :
    let Mh : ℕ := Nat.ceil ((R + L + 20) / L) + 4
    ∀ x0 ∈ Set.Ico (0 : ℝ) L,
      (ballCount (Sigma7Packing ω) (x0, y0) R : ℝ) =
      ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
        ∑ i ∈ (blockCellSites ω n 0).toFinset,
          ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
            if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2 then (1 : ℝ) else 0 := by
  classical
  dsimp only
  set Mh : ℕ := Nat.ceil ((R + L + 20) / L) + 4
  intro x0 hx0
  have hM_y_hi := statWindowBlocks_y_hi ω R y0 hR hy0_hi M hM
  have hM_y_lo := statWindowBlocks_y_lo ω R y0 hR hy0_lo M hM
  have hMh_big : R + L + 20 ≤ ((Mh : ℝ) - 3) * L := by
    have h1 : (Nat.ceil ((R + L + 20) / L) : ℝ) + 4 = (Mh : ℝ) := by unfold Mh; push_cast; ring
    have h2 : (R + L + 20) / L ≤ (Nat.ceil ((R + L + 20) / L) : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ L_pos).mp (by linarith)
  set Box : Finset (Site ω) :=
    (Finset.Ico (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ)).biUnion
      (fun p => (blockCellSites ω p.1 p.2).toFinset)
  have hmem_Box : ∀ s : Site ω,
      s ∈ Box ↔ -(M : ℤ) ≤ s.blk ∧ s.blk < (M : ℤ) ∧ -(Mh : ℤ) ≤ s.horz ∧ s.horz < (Mh : ℤ) := by
    intro s; unfold Box blockCellSites
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Ico, List.mem_toFinset,
      List.mem_append, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨⟨n, m⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; rcases s with ⟨n, isD, k, hk, m⟩
      refine ⟨(n, m), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ?_⟩
      cases isD
      · left; exact ⟨⟨k, hk⟩, rfl⟩
      · right; exact ⟨⟨k, hk⟩, rfl⟩
  have hset : ballSet (Sigma7Packing ω) (x0, y0) R =
      sitePos ω '' (Box.filter (fun s => distSq (sitePos ω s) (x0, y0) ≤ R ^ 2) : Set (Site ω)) := by
    ext p
    simp only [ballSet, Sigma7Packing, closedDisk, Set.mem_inter_iff, Set.mem_range,
      Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, hmem_Box]
    constructor
    · rintro ⟨⟨s, rfl⟩, hd⟩
      have hdy : |(sitePos ω s).2 - y0| ≤ R := by
        unfold distSq normSq dot vsub at hd; dsimp only at hd
        have hsq : ((sitePos ω s).2 - y0) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ((sitePos ω s).1 - x0)]
        rw [abs_le]; constructor <;> nlinarith
      have hdx : |(sitePos ω s).1 - x0| ≤ R := by
        unfold distSq normSq dot vsub at hd; dsimp only at hd
        have hsq : ((sitePos ω s).1 - x0) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ((sitePos ω s).2 - y0)]
        rw [abs_le]; constructor <;> nlinarith
      have hy := sitePos_y_in_block ω s
      have hlo_blk : -(M : ℤ) ≤ s.blk := by
        by_contra hlt; push Not at hlt
        have h1 : blockBaseY ω (s.blk + 1) ≤ blockBaseY ω (-(M : ℤ)) := blockBaseY_mono ω (by omega)
        linarith [(abs_le.mp hdy).1, hy.2, h1, hM_y_lo]
      have hhi_blk : s.blk < (M : ℤ) := by
        by_contra hge; push Not at hge
        have h1 : blockBaseY ω (M : ℤ) ≤ blockBaseY ω s.blk := blockBaseY_mono ω hge
        linarith [(abs_le.mp hdy).2, hy.1, h1, hM_y_hi]
      have hx_near : |(sitePos ω s).1 - (s.horz : ℝ) * L| ≤ 14 := sitePos_x_sub_horz_L_le ω s
      have hx0_lo := hx0.1; have hx0_hi := hx0.2
      have hm_abs : |(s.horz : ℝ)| * L ≤ R + L + 14 := by
        have h1 := abs_le.mp hx_near; have h2 := abs_le.mp hdx
        have h3 : |(s.horz : ℝ) * L| ≤ R + L + 14 := by
          rw [abs_le]; constructor <;> linarith
        rwa [abs_mul, abs_of_pos L_pos] at h3
      have hm_lt : |(s.horz : ℝ)| < (Mh : ℝ) := by
        have : |(s.horz : ℝ)| * L < (Mh : ℝ) * L := by linarith [hMh_big, L_pos]
        exact (mul_lt_mul_iff_left₀ L_pos).mp this
      have hm_lo : -(Mh : ℤ) ≤ s.horz := by
        have : -(Mh : ℝ) < (s.horz : ℝ) := by linarith [(abs_lt.mp hm_lt).1]
        have : -(Mh : ℤ) < s.horz := by exact_mod_cast this
        omega
      have hm_hi : s.horz < (Mh : ℤ) := by
        have : (s.horz : ℝ) < (Mh : ℝ) := (abs_lt.mp hm_lt).2
        exact_mod_cast this
      exact ⟨s, ⟨⟨hlo_blk, hhi_blk, hm_lo, hm_hi⟩, hd⟩, rfl⟩
    · rintro ⟨s, ⟨_, hd⟩, rfl⟩
      exact ⟨⟨s, rfl⟩, hd⟩
  unfold ballCount
  rw [hset, Set.ncard_image_of_injective _ (sitePos_injective ω), Set.ncard_coe_finset,
      Finset.card_filter, Nat.cast_sum]
  -- Decompose sum over `Box` into triple sum over `(n, i, m)`
  let f : Site ω → ℝ := fun s => if distSq (sitePos ω s) (x0, y0) ≤ R ^ 2 then (1 : ℝ) else 0
  have hsum_cast : ∑ s ∈ Box, ((if distSq (sitePos ω s) (x0, y0) ≤ R ^ 2 then 1 else 0 : ℕ) : ℝ) =
      ∑ s ∈ Box, f s := Finset.sum_congr rfl (fun s _ => by by_cases h : distSq (sitePos ω s) (x0, y0) ≤ R ^ 2 <;> simp [f, h])
  rw [hsum_cast]
  unfold Box
  rw [Finset.sum_biUnion]
  · rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro n _
    have hswap : ∀ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
        ∑ s ∈ (blockCellSites ω n m).toFinset, f s =
        ∑ i ∈ (blockCellSites ω n 0).toFinset, f ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩ := by
      intro m _
      refine Finset.sum_bij (fun (s : Site ω) _ => ⟨s.blk, s.isD, s.layer, s.hlayer, 0⟩) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [List.mem_toFinset, blockCellSites, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hs ⊢
        rcases hs with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · left; exact ⟨k, rfl⟩
        · right; exact ⟨k, rfl⟩
      · intro s1 hs1 s2 hs2 heq
        simp only [List.mem_toFinset, blockCellSites, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hs1 hs2
        have hm1 : s1.horz = m := by rcases hs1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        have hm2 : s2.horz = m := by rcases hs2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        rcases s1 with ⟨b1, d1, l1, hl1, z1⟩; rcases s2 with ⟨b2, d2, l2, hl2, z2⟩
        dsimp only at hm1 hm2 heq; subst hm1; subst hm2
        cases heq; rfl
      · intro i hi
        simp only [List.mem_toFinset, blockCellSites, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi
        rcases hi with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨⟨n, false, k.val, k.isLt, m⟩, by simp [blockCellSites], rfl⟩
        · exact ⟨⟨n, true, k.val, k.isLt, m⟩, by simp [blockCellSites], rfl⟩
      · intro s hs
        simp only [List.mem_toFinset, blockCellSites, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hs
        rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
  · intro p _ q _ hpq
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hsp hsq
    simp only [List.mem_toFinset, blockCellSites, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hsp hsq
    have h1 : s.blk = p.1 ∧ s.horz = p.2 := by rcases hsp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
    have h2 : s.blk = q.1 ∧ s.horz = q.2 := by rcases hsq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
    exact hpq (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))

/-- Uniform upper bound on `ballCount (statPacking z) (0, 0) R` for all `z ∈ statDomain`. -/
lemma ballCount_statPacking_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ statDomain, (ballCount (statPacking z) (0, 0) R : ℝ) ≤ C := by
  set M := statWindowBlocks R
  set Mh := Nat.ceil ((R + L + 20) / L) + 4
  refine ⟨(2 * M : ℝ) * 18 * (2 * Mh : ℝ), by positivity, ?_⟩
  rintro ⟨ω, x0, y0⟩ ⟨hx1, hx2, hy1, hy2⟩
  rw [ballCount_statPacking_eq,
      ballCount_eq_triple_sum_at ω y0 R hR hy1 (le_trans (le_of_lt hy2) (blockHeight_le_hB _)) M le_rfl x0 ⟨hx1, hx2⟩]
  have hinner : ∀ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      ∑ i ∈ (blockCellSites ω n 0).toFinset,
        ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
          (if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2 then (1 : ℝ) else 0) ≤
      18 * (2 * Mh : ℝ) := by
    intro n _
    have h1 : ∀ i ∈ (blockCellSites ω n 0).toFinset,
        ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
          (if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2 then (1 : ℝ) else 0) ≤
        (2 * Mh : ℝ) := by
      intro i _
      calc _ ≤ ∑ _m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ), (1 : ℝ) :=
            Finset.sum_le_sum (fun m _ => by split_ifs <;> norm_num)
        _ = ((Finset.Ico (-(Mh : ℤ)) (Mh : ℤ)).card : ℝ) := by simp
        _ = (2 * Mh : ℝ) := by
            rw [Int.card_Ico]
            have hnat : ((Mh : ℤ) - -(Mh : ℤ)).toNat = 2 * Mh := by omega
            rw [hnat]; push_cast; ring
    have hcard_cell : ((blockCellSites ω n 0).toFinset.card : ℝ) ≤ 18 := by
      have hle : (blockCellSites ω n 0).toFinset.card ≤ (blockCellSites ω n 0).length :=
        List.toFinset_card_le _
      have hlen : (blockCellSites ω n 0).length ≤ 18 := by
        unfold blockCellSites; simp; have := blockH_le_nine (ω n); omega
      exact_mod_cast le_trans hle hlen
    calc _ ≤ ∑ _i ∈ (blockCellSites ω n 0).toFinset, (2 * Mh : ℝ) := Finset.sum_le_sum h1
      _ = ((blockCellSites ω n 0).toFinset.card : ℝ) * (2 * Mh : ℝ) := by simp
      _ ≤ 18 * (2 * Mh : ℝ) := mul_le_mul_of_nonneg_right hcard_cell (by positivity)
  calc _ ≤ ∑ _n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), (18 * (2 * Mh : ℝ)) := Finset.sum_le_sum hinner
    _ = ((Finset.Ico (-(M : ℤ)) (M : ℤ)).card : ℝ) * (18 * (2 * Mh : ℝ)) := by simp
    _ = (2 * M : ℝ) * 18 * (2 * Mh : ℝ) := by
        rw [Int.card_Ico]
        have : ((M : ℤ) - -(M : ℤ)).toNat = 2 * M := by omega
        rw [this]; push_cast; ring

/-- Exact identity for shifted horizontal-phase average: for `y₀ ∈ [0, hB]`, `R ≥ 0`,
and `M ≥ statWindowBlocks R`,
`horizAvgBallCountAt ω y₀ R = ∑ n ∈ Finset.Ico (-M) M, blockChordSumAt ω y₀ R n`. -/
lemma horizAvgBallCountAt_eq_sum_chords (ω : ℤ → Bool) (y0 R : ℝ) (hR : 0 ≤ R)
    (hy0_lo : 0 ≤ y0) (hy0_hi : y0 ≤ hB) (M : ℕ) (hM : statWindowBlocks R ≤ M) :
    horizAvgBallCountAt ω y0 R =
    ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), blockChordSumAt ω y0 R n := by
  classical
  set Mh : ℕ := Nat.ceil ((R + L + 20) / L) + 4
  have hMh_big : R + L + 20 ≤ ((Mh : ℝ) - 3) * L := by
    have h1 : (Nat.ceil ((R + L + 20) / L) : ℝ) + 4 = (Mh : ℝ) := by unfold Mh; push_cast; ring
    have h2 : (R + L + 20) / L ≤ (Nat.ceil ((R + L + 20) / L) : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ L_pos).mp (by linarith)
  have hball_sum := ballCount_eq_triple_sum_at ω y0 R hR hy0_lo hy0_hi M hM
  dsimp only at hball_sum
  have hlayer_avg : ∀ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      ∀ i ∈ (blockCellSites ω n 0).toFinset,
      (1 / L) * ∫ x0 in Set.Ico (0 : ℝ) L,
        (∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
          if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2 then (1 : ℝ) else 0) =
      chordLen R ((sitePos ω i).2 - y0) := by
    intro n _ i hi
    have hi0 : i.horz = 0 := by
      simp only [List.mem_toFinset, blockCellSites, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi
      rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    set c : ℝ := (sitePos ω i).1
    set dy : ℝ := (sitePos ω i).2 - y0
    have hsite_m : ∀ m : ℤ,
        sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩ = (c + (m : ℝ) * L, (sitePos ω i).2) := by
      intro m
      rcases i with ⟨b, d, k, hk, z⟩; dsimp only at hi0; subst hi0
      unfold c sitePos
      cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_mul, zero_add] <;>
        ext <;> dsimp <;> ring
    have hc_abs : |c| ≤ 14 := by
      have := sitePos_x_sub_horz_L_le ω i
      rw [hi0, Int.cast_zero, zero_mul, sub_zero] at this
      exact this
    by_cases hy : R ^ 2 < dy ^ 2
    · have hzero : ∀ x0 : ℝ,
          ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
            (if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2 then (1 : ℝ) else 0) = 0 := by
        intro x0
        apply Finset.sum_eq_zero; intro m _
        have hnot : ¬ (distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2) := by
          rw [hsite_m m]; unfold distSq normSq dot vsub; dsimp only
          nlinarith [sq_nonneg (c + (m : ℝ) * L - x0)]
        simp only [hnot, ↓reduceIte]
      simp only [hzero, integral_zero, mul_zero]
      unfold chordLen
      rw [max_eq_right (by linarith), Real.sqrt_zero, mul_zero]
    · push Not at hy
      set r : ℝ := Real.sqrt (R ^ 2 - dy ^ 2)
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hr_sq : r ^ 2 = R ^ 2 - dy ^ 2 := Real.sq_sqrt (by linarith)
      have hr_le_R : r ≤ R := by
        calc r = Real.sqrt (R ^ 2 - dy ^ 2) := rfl
          _ ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg dy])
          _ = R := Real.sqrt_sq hR
      have hterm_ind : ∀ m : ℤ, ∀ x0 : ℝ,
          (if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2 then (1 : ℝ) else 0) =
          (Set.Icc (c + (m : ℝ) * L - r) (c + (m : ℝ) * L + r)).indicator (fun _ => (1 : ℝ)) x0 := by
        intro m x0
        have hiff : distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2 ↔
            x0 ∈ Set.Icc (c + (m : ℝ) * L - r) (c + (m : ℝ) * L + r) := by
          rw [hsite_m m]; unfold distSq normSq dot vsub; dsimp only; simp only [Set.mem_Icc]
          constructor
          · intro h; have hsq : (x0 - (c + (m : ℝ) * L)) ^ 2 ≤ r ^ 2 := by nlinarith only [h, hr_sq]
            constructor <;> nlinarith only [hsq, hr0]
          · rintro ⟨h1, h2⟩; have hsq : (x0 - (c + (m : ℝ) * L)) ^ 2 ≤ r ^ 2 := by nlinarith only [h1, h2]
            nlinarith only [hsq, hr_sq]
        by_cases h : x0 ∈ Set.Icc (c + (m : ℝ) * L - r) (c + (m : ℝ) * L + r)
        · rw [Set.indicator_of_mem h]; simp only [hiff.mpr h, ↓reduceIte]
        · rw [Set.indicator_of_notMem h]; simp only [show ¬(distSq _ _ ≤ R ^ 2) from fun h' => h (hiff.mp h'), ↓reduceIte]
      have hint_term : ∀ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
          IntegrableOn (fun x0 : ℝ =>
            (Set.Icc (c + (m : ℝ) * L - r) (c + (m : ℝ) * L + r)).indicator (fun _ => (1 : ℝ)) x0)
            (Set.Ico 0 L) volume := fun m _ =>
        (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne)).indicator measurableSet_Icc
      have hsum_int :
          ∫ x0 in Set.Ico (0 : ℝ) L,
            (∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
              if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2 then (1 : ℝ) else 0) =
          ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
            (volume (Set.Icc (c - r) (c + r) ∩ Set.Ico (-(m : ℝ) * L) ((-(m : ℝ) + 1) * L))).toReal := by
        have hcongr : (fun x0 : ℝ => ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
            if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2 then (1 : ℝ) else 0) =
            fun x0 : ℝ => ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
              (Set.Icc (c + (m : ℝ) * L - r) (c + (m : ℝ) * L + r)).indicator (fun _ => (1 : ℝ)) x0 := by
          ext x0; exact Finset.sum_congr rfl (fun m _ => hterm_ind m x0)
        rw [hcongr, integral_finsetSum _ hint_term]
        apply Finset.sum_congr rfl; intro m _
        rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
            measureReal_def, Set.inter_comm]
        have hpre : (fun u : ℝ => u + (m : ℝ) * L) ⁻¹'
            (Set.Icc (c + (m : ℝ) * L - r) (c + (m : ℝ) * L + r) ∩ Set.Ico 0 L) =
            Set.Icc (c - r) (c + r) ∩ Set.Ico (-(m : ℝ) * L) ((-(m : ℝ) + 1) * L) := by
          ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico]
          constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        rw [← hpre, measure_preimage_add_right]
      have hdisj : Set.PairwiseDisjoint (Finset.Ico (-(Mh : ℤ)) (Mh : ℤ) : Set ℤ)
          (fun m => Set.Icc (c - r) (c + r) ∩ Set.Ico (-(m : ℝ) * L) ((-(m : ℝ) + 1) * L)) := by
        intro m1 _ m2 _ hne
        rw [Function.onFun, Set.disjoint_left]
        rintro u ⟨_, h1⟩ ⟨_, h2⟩
        simp only [Set.mem_Ico] at h1 h2
        rcases Int.lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (m1 : ℝ) + 1 ≤ (m2 : ℝ) := by exact_mod_cast (by omega : m1 + 1 ≤ m2)
          nlinarith only [hle, h1.1, h2.2, L_pos]
        · have hle : (m2 : ℝ) + 1 ≤ (m1 : ℝ) := by exact_mod_cast (by omega : m2 + 1 ≤ m1)
          nlinarith only [hle, h2.1, h1.2, L_pos]
      have hunion : (⋃ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
          (Set.Icc (c - r) (c + r) ∩ Set.Ico (-(m : ℝ) * L) ((-(m : ℝ) + 1) * L))) =
          Set.Icc (c - r) (c + r) := by
        ext u
        simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_inter_iff, Set.mem_Icc]
        constructor
        · rintro ⟨_, _, hu, _⟩; exact hu
        · intro hu
          set m : ℤ := -⌊u / L⌋
          have hf1 : (⌊u / L⌋ : ℝ) ≤ u / L := Int.floor_le _
          have hf2 : u / L < (⌊u / L⌋ : ℝ) + 1 := Int.lt_floor_add_one _
          have hu_lo : -(m : ℝ) * L ≤ u := by
            have : -(m : ℝ) = (⌊u / L⌋ : ℝ) := by simp [m]
            rw [this]; exact (le_div_iff₀ L_pos).mp hf1
          have hu_hi : u < (-(m : ℝ) + 1) * L := by
            have : -(m : ℝ) = (⌊u / L⌋ : ℝ) := by simp [m]
            rw [this]; exact (div_lt_iff₀ L_pos).mp hf2
          have hu_abs : |u| ≤ R + 14 := by
            have := abs_le.mp hc_abs; rw [abs_le]; constructor <;> linarith only [hu.1, hu.2, this.1, this.2, hr_le_R]
          have hm_lo : -(Mh : ℤ) ≤ m := by
            by_contra hlt; push Not at hlt
            have hle : (m : ℝ) ≤ -(Mh : ℝ) - 1 := by exact_mod_cast (by omega : m ≤ -(Mh : ℤ) - 1)
            have h1 : ((Mh : ℝ) + 1) * L ≤ -(m : ℝ) * L := by nlinarith only [hle, L_pos]
            linarith only [h1, hu_lo, (abs_le.mp hu_abs).2, hMh_big, L_pos]
          have hm_hi : m < (Mh : ℤ) := by
            by_contra hge; push Not at hge
            have hle : (Mh : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
            have h1 : (-(m : ℝ) + 1) * L ≤ (-(Mh : ℝ) + 1) * L := by nlinarith only [hle, L_pos]
            linarith only [h1, hu_hi, (abs_le.mp hu_abs).1, hMh_big, L_pos]
          exact ⟨m, ⟨hm_lo, hm_hi⟩, hu, ⟨hu_lo, hu_hi⟩⟩
      have hfin : ∀ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
          volume (Set.Icc (c - r) (c + r) ∩ Set.Ico (-(m : ℝ) * L) ((-(m : ℝ) + 1) * L)) ≠ ⊤ := fun m _ =>
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
      have hsum_vol : ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
            (volume (Set.Icc (c - r) (c + r) ∩ Set.Ico (-(m : ℝ) * L) ((-(m : ℝ) + 1) * L))).toReal =
          2 * r := by
        rw [← ENNReal.toReal_sum hfin,
            ← measure_biUnion_finset hdisj (fun _ _ => measurableSet_Icc.inter measurableSet_Ico),
            hunion, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hr0])]
        ring
      rw [hsum_int, hsum_vol]
      unfold chordLen
      rw [max_eq_left (by linarith only [hy])]
      ring
  unfold horizAvgBallCountAt
  have hint_layer : ∀ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      ∀ i ∈ (blockCellSites ω n 0).toFinset,
      IntegrableOn (fun x0 : ℝ =>
        ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
          if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2 then (1 : ℝ) else 0)
        (Set.Ico 0 L) volume := by
    intro n _ i _
    apply integrable_finsetSum; intro m _
    have hmeas : MeasurableSet {x0 : ℝ | distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2} := by
      have hcont : Continuous (fun x0 : ℝ => distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0)) := by
        unfold distSq normSq dot vsub; fun_prop
      exact (isClosed_le hcont continuous_const).measurableSet
    have hind : (fun x0 : ℝ => if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2 then (1 : ℝ) else 0) =
        {x0 : ℝ | distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2}.indicator (fun _ => (1 : ℝ)) := by
      ext x0; by_cases h : distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2 <;> simp [h]
    rw [hind]
    exact (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne)).indicator hmeas
  rw [setIntegral_congr_fun measurableSet_Ico hball_sum,
      integral_finsetSum _ (fun n hn => integrable_finsetSum _ (hint_layer n hn)),
      Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n hn
  rw [integral_finsetSum _ (hint_layer n hn), Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i hi => hlayer_avg n hn i hi)]
  unfold blockChordSumAt
  have hnd : (blockCellSites ω n 0).Nodup := by
    unfold blockCellSites
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange _).map (fun a b h => Fin.ext (by simp at h; exact h)),
            (List.nodup_finRange _).map (fun a b h => Fin.ext (by simp at h; exact h)), ?_⟩
    intro u hu v hv huv
    simp only [List.mem_map] at hu hv
    rcases hu with ⟨_, _, rfl⟩; rcases hv with ⟨_, _, rfl⟩
    have := congrArg Site.isD huv; simp at this
  exact List.sum_toFinset _ hnd

/-- Exact integral of `chordLen R (yc - t)` over any interval `[A, B]` containing `[yc - R, yc + R]`. -/
lemma integral_chordLen_eq (R yc A B : ℝ) (hR : 0 ≤ R) (hA : A ≤ yc - R) (hB : yc + R ≤ B) :
    ∫ t in A..B, chordLen R (yc - t) = Real.pi * R ^ 2 / L := by
  have hcont : Continuous (fun t : ℝ => chordLen R (yc - t)) := by
    unfold chordLen
    exact continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.sub ((continuous_const.sub continuous_id).pow 2)).max continuous_const))
  have hsplit1 : ∫ t in A..B, chordLen R (yc - t) =
      (∫ t in A..(yc - R), chordLen R (yc - t)) + ∫ t in (yc - R)..B, chordLen R (yc - t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hsplit2 : ∫ t in (yc - R)..B, chordLen R (yc - t) =
      (∫ t in (yc - R)..(yc + R), chordLen R (yc - t)) + ∫ t in (yc + R)..B, chordLen R (yc - t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hleft : ∫ t in A..(yc - R), chordLen R (yc - t) = 0 := by
    have hzero : ∀ t ∈ Set.uIcc A (yc - R), chordLen R (yc - t) = 0 := by
      intro t ht
      rw [Set.uIcc_of_le hA] at ht
      exact chordLen_eq_zero_of_abs_ge hR (by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2])
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hright : ∫ t in (yc + R)..B, chordLen R (yc - t) = 0 := by
    have hzero : ∀ t ∈ Set.uIcc (yc + R) B, chordLen R (yc - t) = 0 := by
      intro t ht
      rw [Set.uIcc_of_le hB] at ht
      exact chordLen_eq_zero_of_abs_ge hR (by rw [abs_of_nonpos (by linarith [ht.1])]; linarith [ht.1])
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  rw [hsplit1, hsplit2, hleft, hright, zero_add, add_zero]
  by_cases hR0 : R = 0
  · subst hR0; simp
  have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  have hshift : ∫ t in (yc - R)..(yc + R), chordLen R (yc - t) =
      ∫ u in (-R)..R, chordLen R u := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun u => chordLen R u) yc (a := yc - R) (b := yc + R)
    rw [sub_sub_cancel, sub_add_cancel_left] at h1
    exact h1
  rw [hshift]
  have hcongr : ∀ u ∈ Set.uIcc (-R) R, chordLen R u = (2 / L) * Real.sqrt (R ^ 2 - u ^ 2) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    unfold chordLen
    rw [max_eq_left (by nlinarith [hu.1, hu.2])]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hscale : ∫ u in (-R)..R, Real.sqrt (R ^ 2 - u ^ 2) = R ^ 2 * ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) := by
    have hne : R ≠ 0 := ne_of_gt hRpos
    have h1 := intervalIntegral.integral_comp_mul_left (fun u => Real.sqrt (R ^ 2 - u ^ 2)) (c := R) (a := -1) (b := 1) hne
    have h2 : ∀ s : ℝ, Real.sqrt (R ^ 2 - (R * s) ^ 2) = R * Real.sqrt (1 - s ^ 2) := by
      intro s
      have heq : R ^ 2 - (R * s) ^ 2 = R ^ 2 * (1 - s ^ 2) := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR]
    simp only [mul_neg, mul_one, smul_eq_mul] at h1
    have h3 : ∫ s in (-1 : ℝ)..1, Real.sqrt (R ^ 2 - (R * s) ^ 2) =
        R * ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) := by
      simp_rw [h2]; exact intervalIntegral.integral_const_mul R _
    rw [h3] at h1
    have := congrArg (fun x => R * x) h1
    field_simp [hne] at this ⊢
    linarith
  rw [hscale, integral_sqrt_one_sub_sq]
  field_simp [L_ne_zero]

private lemma stat_hA_gt_four : (4 : ℝ) < hA := by
  rw [hA_eq, lt_div_iff₀ s7_pos]
  have h1 : (173 / 100 : ℝ) * (4 + 2 * (141 / 100)) ≤ s3 * (4 + 2 * s2) :=
    mul_le_mul (le_of_lt s3_bounds.1) (by linarith [s2_bounds.1]) (by norm_num) (le_of_lt s3_pos)
  linarith [h1, s7_bounds.2]

private lemma stat_hB_gt_six : (6 : ℝ) < hB := by
  rw [hB_eq, lt_div_iff₀ s7_pos]
  have h1 : (173 / 100 : ℝ) * (7 + 2 * (141 / 100)) ≤ s3 * (7 + 2 * s2) :=
    mul_le_mul (le_of_lt s3_bounds.1) (by linarith [s2_bounds.1]) (by norm_num) (le_of_lt s3_pos)
  linarith [h1, s7_bounds.2]

private lemma stat_hB_lt_seven : hB < (7 : ℝ) := by
  rw [hB_eq, div_lt_iff₀ s7_pos]
  have h1 : s3 * (7 + 2 * s2) ≤ (174 / 100 : ℝ) * (7 + 2 * (142 / 100)) :=
    mul_le_mul (le_of_lt s3_bounds.2) (by linarith [s2_bounds.2]) (by linarith [s2_pos]) (by norm_num)
  linarith [h1, s7_bounds.1]

set_option maxHeartbeats 800000 in
/-- **Exact intensity of the stationary Bernoulli point process**:
for every `v ∈ ℝ²` and `R ≥ 0`, `𝔼[N_Φ(B(v, R))] = rhoBarRun * π * R²`. -/
theorem statBallCount_mean (v : Vec2) (R : ℝ) (hR : 0 ≤ R) :
    ∫ z, (ballCount (statPacking z) v R : ℝ) ∂statMeasure = rhoBarRun * Real.pi * R ^ 2 := by
  -- First reduce `v` to `(0, 0)` by stationarity!
  have hshift_eq : ∫ z, (ballCount (statPacking z) v R : ℝ) ∂statMeasure =
      ∫ z, (ballCount (statPacking z) (0, 0) R : ℝ) ∂statMeasure := by
    have hmp := statMeasure_shift_measurePreserving v
    have hfun : (fun z => (ballCount (statPacking z) v R : ℝ)) =
        (fun z => (ballCount (statPacking z) (0, 0) R : ℝ)) ∘ statShift v := by
      ext z; exact congrArg Nat.cast (ballCount_statPacking_shift v R z)
    rw [hfun]
    have hm : AEStronglyMeasurable (fun z => (ballCount (statPacking z) (0, 0) R : ℝ)) statMeasure :=
      (measurable_statBallCount_zero R).aestronglyMeasurable
    have hmap := MeasureTheory.integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  rw [hshift_eq, statMeasure_integral_eq]
  set M' := statWindowBlocks R
  -- Integrability on `statDomain` from the uniform bound
  obtain ⟨C, hC0, hCbnd⟩ := ballCount_statPacking_bound R hR
  have hint_dom : IntegrableOn (fun z : StatSample => (ballCount (statPacking z) (0, 0) R : ℝ))
      statDomain statAmbientMeasure := by
    refine IntegrableOn.of_bound (by rw [statAmbientMeasure_statDomain]; exact ENNReal.ofReal_lt_top)
      (measurable_statBallCount_zero R).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_statDomain] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hCbnd z hz
  -- Rewrite `∫ z in statDomain` via `integral_prod` on `iidSeqMeasure.prod (volume.prod volume)`
  have hdom_ind : ∫ z in statDomain, (ballCount (statPacking z) (0, 0) R : ℝ) ∂statAmbientMeasure =
      ∫ z, statDomain.indicator (fun z => (ballCount (statPacking z) (0, 0) R : ℝ)) z ∂statAmbientMeasure :=
    (integral_indicator measurableSet_statDomain).symm
  rw [hdom_ind]
  have hint_ind : Integrable (statDomain.indicator (fun z => (ballCount (statPacking z) (0, 0) R : ℝ)))
      statAmbientMeasure :=
    (integrable_indicator_iff measurableSet_statDomain).mpr hint_dom
  unfold statAmbientMeasure at hint_ind ⊢
  rw [MeasureTheory.integral_prod _ hint_ind]
  -- Evaluate the inner `(x₀, y₀)` integral for each fixed `ω`
  have hinner_ω : ∀ ω : ℤ → Bool,
      ∫ p : ℝ × ℝ, statDomain.indicator (fun z => (ballCount (statPacking z) (0, 0) R : ℝ)) (ω, p)
        ∂(volume.prod volume) =
      L * ∫ y0 in Set.Ico (0 : ℝ) (blockHeight (ω 0)),
        (∑ n ∈ Finset.Ico (-(M' : ℤ)) (M' : ℤ), blockChordSumAt ω y0 R n) := by
    intro ω
    have hind_eq : (fun p : ℝ × ℝ =>
        statDomain.indicator (fun z => (ballCount (statPacking z) (0, 0) R : ℝ)) (ω, p)) =
        (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) (blockHeight (ω 0))).indicator
          (fun p => (ballCount (Sigma7Packing ω) p R : ℝ)) := by
      ext ⟨x0, y0⟩
      by_cases h : x0 ∈ Set.Ico (0 : ℝ) L ∧ y0 ∈ Set.Ico (0 : ℝ) (blockHeight (ω 0))
      · have h1 : (ω, x0, y0) ∈ statDomain := ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
        have h2 : (x0, y0) ∈ Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) (blockHeight (ω 0)) := h
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, ballCount_statPacking_eq]
      · have h1 : (ω, x0, y0) ∉ statDomain := fun hm => h ⟨⟨hm.1, hm.2.1⟩, ⟨hm.2.2.1, hm.2.2.2⟩⟩
        have h2 : (x0, y0) ∉ Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) (blockHeight (ω 0)) := h
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hind_eq, integral_indicator (measurableSet_Ico.prod measurableSet_Ico)]
    have hint_xy : IntegrableOn (fun p : ℝ × ℝ => (ballCount (Sigma7Packing ω) p R : ℝ))
        (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) (blockHeight (ω 0))) (volume.prod volume) := by
      have hmeas_p : Measurable (fun p : ℝ × ℝ => (ballCount (Sigma7Packing ω) p R : ℝ)) := by
        have : (fun p : ℝ × ℝ => (ballCount (Sigma7Packing ω) p R : ℝ)) =
            (fun z => (ballCount (statPacking z) (0, 0) R : ℝ)) ∘ (fun p => (ω, p)) := by
          ext ⟨x0, y0⟩; exact (congrArg Nat.cast (ballCount_statPacking_eq ω x0 y0 R)).symm
        rw [this]; exact (measurable_statBallCount_zero R).comp measurable_prodMk_left
      refine IntegrableOn.of_bound
        (by rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        hmeas_p.aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with ⟨x0, y0⟩ ⟨hx, hy⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), ← ballCount_statPacking_eq]
      exact hCbnd (ω, x0, y0) ⟨hx.1, hx.2, hy.1, hy.2⟩
    have hint_xy' : Integrable (fun p : ℝ × ℝ => (ballCount (Sigma7Packing ω) p R : ℝ))
        ((volume.restrict (Set.Ico (0 : ℝ) L)).prod (volume.restrict (Set.Ico (0 : ℝ) (blockHeight (ω 0))))) := by
      rwa [Measure.prod_restrict]
    rw [← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint_xy']
    have hy_congr : ∀ y0 ∈ Set.Ico (0 : ℝ) (blockHeight (ω 0)),
        ∫ x0 in Set.Ico (0 : ℝ) L, (ballCount (Sigma7Packing ω) (x0, y0) R : ℝ) =
        L * ∑ n ∈ Finset.Ico (-(M' : ℤ)) (M' : ℤ), blockChordSumAt ω y0 R n := by
      intro y0 hy0
      have hch := horizAvgBallCountAt_eq_sum_chords ω y0 R hR hy0.1
        (le_trans (le_of_lt hy0.2) (blockHeight_le_hB _)) M' le_rfl
      unfold horizAvgBallCountAt at hch
      have := congrArg (fun t => L * t) hch
      field_simp [L_ne_zero] at this
      linarith
    rw [setIntegral_congr_fun measurableSet_Ico hy_congr, integral_const_mul]
  simp_rw [hinner_ω, integral_const_mul]
  -- Swap finite sum over `n ∈ Ico (-M') M'` outside `∫ ω` and `∫ y0`
  have hchord_cont : ∀ ω : ℤ → Bool, ∀ n : ℤ, Continuous (fun y0 : ℝ => blockChordSumAt ω y0 R n) := by
    intro ω n
    unfold blockChordSumAt
    have hlist : ∀ l : List (Site ω), Continuous (fun y0 : ℝ => (l.map (fun i => chordLen R ((sitePos ω i).2 - y0))).sum) := by
      intro l; induction l with
      | nil => simp; exact continuous_const
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha : Continuous (fun y0 : ℝ => chordLen R ((sitePos ω a).2 - y0)) := by
          unfold chordLen
          exact continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.sub ((continuous_const.sub continuous_id).pow 2)).max continuous_const))
        exact ha.add ih
    exact hlist _
  have hchord_bnd : ∀ ω : ℤ → Bool, ∀ y0 : ℝ, ∀ n : ℤ,
      ‖blockChordSumAt ω y0 R n‖ ≤ 18 * ((2 / L) * R) := by
    intro ω y0 n
    unfold blockChordSumAt
    have hpt : ∀ i ∈ blockCellSites ω n 0, 0 ≤ chordLen R ((sitePos ω i).2 - y0) ∧
        chordLen R ((sitePos ω i).2 - y0) ≤ (2 / L) * R := by
      intro i _
      refine ⟨chordLen_nonneg _ _, ?_⟩
      unfold chordLen
      have hL := L_pos
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc Real.sqrt (max (R ^ 2 - ((sitePos ω i).2 - y0) ^ 2) 0)
          ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt (max_le (by nlinarith [sq_nonneg ((sitePos ω i).2 - y0)]) (sq_nonneg R))
        _ = R := Real.sqrt_sq hR
    have hnn : 0 ≤ ((blockCellSites ω n 0).map (fun i => chordLen R ((sitePos ω i).2 - y0))).sum := by
      have : ∀ l : List (Site ω), (∀ i ∈ l, 0 ≤ chordLen R ((sitePos ω i).2 - y0)) →
          0 ≤ (l.map (fun i => chordLen R ((sitePos ω i).2 - y0))).sum := by
        intro l hl; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith [hl a (List.mem_cons_self ..), ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]
      exact this _ (fun i hi => (hpt i hi).1)
    have hle : ((blockCellSites ω n 0).map (fun i => chordLen R ((sitePos ω i).2 - y0))).sum ≤
        ((blockCellSites ω n 0).length : ℝ) * ((2 / L) * R) := by
      have : ∀ l : List (Site ω), (∀ i ∈ l, chordLen R ((sitePos ω i).2 - y0) ≤ (2 / L) * R) →
          (l.map (fun i => chordLen R ((sitePos ω i).2 - y0))).sum ≤ (l.length : ℝ) * ((2 / L) * R) := by
        intro l hl; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hl a (List.mem_cons_self ..), ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]
      exact this _ (fun i hi => (hpt i hi).2)
    have hlen : ((blockCellSites ω n 0).length : ℝ) ≤ 18 := by
      exact_mod_cast (by unfold blockCellSites; simp; have := blockH_le_nine (ω n); omega :
        (blockCellSites ω n 0).length ≤ 18)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hL := L_pos
    exact le_trans hle (mul_le_mul_of_nonneg_right hlen (by positivity))
  have hint_y : ∀ ω : ℤ → Bool, ∀ n : ℤ,
      IntegrableOn (fun y0 : ℝ => blockChordSumAt ω y0 R n) (Set.Ico (0 : ℝ) (blockHeight (ω 0))) volume := by
    intro ω n
    exact (hchord_cont ω n).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hswap_y : ∀ ω : ℤ → Bool,
      ∫ y0 in Set.Ico (0 : ℝ) (blockHeight (ω 0)),
        (∑ n ∈ Finset.Ico (-(M' : ℤ)) (M' : ℤ), blockChordSumAt ω y0 R n) =
      ∑ n ∈ Finset.Ico (-(M' : ℤ)) (M' : ℤ),
        ∫ y0 in Set.Ico (0 : ℝ) (blockHeight (ω 0)), blockChordSumAt ω y0 R n :=
    fun ω => integral_finsetSum _ (fun n _ => hint_y ω n)
  simp_rw [hswap_y]
  -- Define shifted integrand `J n ω = ∫ y0 in Ico 0 (blockHeight (ω 0)), blockChordSumAt ω y0 R n`
  let J : ℤ → (ℤ → Bool) → ℝ := fun n ω =>
    ∫ y0 in Set.Ico (0 : ℝ) (blockHeight (ω 0)), blockChordSumAt ω y0 R n
  -- Key identity: `J n (shiftSeq (-n) ω')` equals the interval integral over `[Y_{-n}, Y_{-n+1})` of block-0 chord sums!
  have hJ_shift : ∀ n : ℤ, ∀ ω' : ℤ → Bool,
      J n (shiftSeq (-n) ω') =
      ∫ t in (blockBaseY ω' (-n))..(blockBaseY ω' (-n + 1)),
        ((blockCellSites ω' 0 0).map (fun i => chordLen R ((sitePos ω' i).2 - t))).sum := by
    intro n ω'
    unfold J
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (blockHeight_pos _).le]
    have hbh : blockHeight (shiftSeq (-n) ω' 0) = blockHeight (ω' (-n)) := by simp [shiftSeq]
    rw [hbh]
    -- Compare `blockChordSumAt (shiftSeq (-n) ω') y0 R n` with block 0 of `ω'` shifted by `blockBaseY ω' (-n)`!
    have hblk_eq : ∀ y0 : ℝ,
        blockChordSumAt (shiftSeq (-n) ω') y0 R n =
        ((blockCellSites ω' 0 0).map (fun i => chordLen R ((sitePos ω' i).2 - (y0 + blockBaseY ω' (-n))))).sum := by
      intro y0
      unfold blockChordSumAt blockCellSites
      simp only [List.map_append, List.sum_append, List.map_map]
      have hω_n : shiftSeq (-n) ω' n = ω' 0 := by simp [shiftSeq]
      have hH : blockH (shiftSeq (-n) ω' n) = blockH (ω' 0) := congrArg blockH hω_n
      have hYn : blockBaseY (shiftSeq (-n) ω') n = -blockBaseY ω' (-n) := by
        rw [blockBaseY_shiftSeq, add_neg_cancel, blockBaseY_zero, zero_sub]
      have hlist_congr : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f₁ : Fin m₁ → ℝ) (f₂ : Fin m₂ → ℝ),
          (∀ (k : ℕ) (h1 : k < m₁) (h2 : k < m₂), f₁ ⟨k, h1⟩ = f₂ ⟨k, h2⟩) →
          ((List.finRange m₁).map f₁).sum = ((List.finRange m₂).map f₂).sum := by
        intro m₁ m₂ hm f₁ f₂ hf; subst hm
        congr 1; apply List.map_congr_left; intro k _; exact hf k.val k.isLt k.isLt
      congr 1
      · refine hlist_congr hH _ _ (fun k _ _ => ?_)
        dsimp only [Function.comp_apply]; unfold sitePos
        simp only [Bool.false_eq_true, ↓reduceIte, hYn, blockBaseY_zero]; congr 1; ring
      · refine hlist_congr hH _ _ (fun k _ _ => ?_)
        dsimp only [Function.comp_apply]; unfold sitePos
        simp only [↓reduceIte, hYn, hω_n, blockBaseY_zero]; congr 1; ring
    simp_rw [hblk_eq]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun t => ((blockCellSites ω' 0 0).map (fun i => chordLen R ((sitePos ω' i).2 - t))).sum)
      (blockBaseY ω' (-n)) (a := 0) (b := blockHeight (ω' (-n)))
    rw [zero_add, add_comm (blockHeight (ω' (-n))), ← blockBaseY_succ ω' (-n)] at hcomp
    exact hcomp
  have hJ_int : ∀ n : ℤ, Integrable (J n) iidSeqMeasure := by
    intro n
    -- Measurability via `hJ_shift` and continuity in `t`, bounded uniformly by `hB * 18 * (2/L) * R`
    have hJ_meas : Measurable (J n) := by
      -- Since `J n ω = (J n ∘ shiftSeq (-n)) (shiftSeq n ω)`, it suffices to show `ω' ↦ J n (shiftSeq (-n) ω')` is measurable!
      have hcomp_eq : J n = (fun ω' => J n (shiftSeq (-n) ω')) ∘ shiftSeq n := by
        ext ω; simp [shiftSeq_add, shiftSeq_zero]
      rw [hcomp_eq]
      refine Measurable.comp ?_ (measurable_shiftSeq n)
      have hfun_eq : (fun ω' => J n (shiftSeq (-n) ω')) =
          fun ω' => if ω' 0 = false then
              ∫ t in (blockBaseY ω' (-n))..(blockBaseY ω' (-n + 1)),
                ((blockCellSites (fun _ => false) 0 0).map (fun i => chordLen R ((sitePos (fun _ => false) i).2 - t))).sum
            else
              ∫ t in (blockBaseY ω' (-n))..(blockBaseY ω' (-n + 1)),
                ((blockCellSites (fun _ => true) 0 0).map (fun i => chordLen R ((sitePos (fun _ => true) i).2 - t))).sum := by
        ext ω'
        rw [hJ_shift n ω']
        have hcell_eq : ∀ (b : Bool), ω' 0 = b →
            (fun t : ℝ => ((blockCellSites ω' 0 0).map (fun i => chordLen R ((sitePos ω' i).2 - t))).sum) =
            (fun t : ℝ => ((blockCellSites (fun _ => b) 0 0).map (fun i => chordLen R ((sitePos (fun _ => b) i).2 - t))).sum) := by
          intro b hb; ext t
          unfold blockCellSites
          simp only [List.map_append, List.sum_append, List.map_map]
          have hH : blockH (ω' 0) = blockH b := congrArg blockH hb
          have hlc : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f₁ : Fin m₁ → ℝ) (f₂ : Fin m₂ → ℝ),
              (∀ (k : ℕ) (h1 : k < m₁) (h2 : k < m₂), f₁ ⟨k, h1⟩ = f₂ ⟨k, h2⟩) →
              ((List.finRange m₁).map f₁).sum = ((List.finRange m₂).map f₂).sum := by
            intro m₁ m₂ hm f₁ f₂ hf; subst hm
            congr 1; apply List.map_congr_left; intro k _; exact hf k.val k.isLt k.isLt
          congr 1
          · refine hlc hH _ _ (fun k _ _ => ?_)
            dsimp only [Function.comp_apply]; unfold sitePos
            simp only [Bool.false_eq_true, ↓reduceIte, blockBaseY_zero]
          · refine hlc hH _ _ (fun k _ _ => ?_)
            dsimp only [Function.comp_apply]; unfold sitePos
            simp only [↓reduceIte, hb, blockBaseY_zero]
        cases h0 : ω' 0
        · simp only [↓reduceIte]; rw [hcell_eq false h0]
        · simp only [Bool.true_eq_false, ↓reduceIte]; rw [hcell_eq true h0]
      rw [hfun_eq]
      have hbranch : ∀ b : Bool,
          Measurable (fun ω' : ℤ → Bool =>
            ∫ t in (blockBaseY ω' (-n))..(blockBaseY ω' (-n + 1)),
              ((blockCellSites (fun _ => b) 0 0).map (fun i => chordLen R ((sitePos (fun _ => b) i).2 - t))).sum) := by
        intro b
        let g : ℝ → ℝ := fun t => ((blockCellSites (fun _ => b) 0 0).map (fun i => chordLen R ((sitePos (fun _ => b) i).2 - t))).sum
        have hg_cont : Continuous g := hchord_cont (fun _ => b) 0
        let G : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
        have hG_cont : Continuous G := intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0
        have hdiff : ∀ ω' : ℤ → Bool,
            ∫ t in (blockBaseY ω' (-n))..(blockBaseY ω' (-n + 1)), g t =
            G (blockBaseY ω' (-n + 1)) - G (blockBaseY ω' (-n)) := fun ω' =>
          (intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable 0 (blockBaseY ω' (-n)))
            (hg_cont.intervalIntegrable (blockBaseY ω' (-n)) (blockBaseY ω' (-n + 1)))).symm |> fun h => by
              unfold G; linarith
        change Measurable (fun ω' : ℤ → Bool => ∫ t in (blockBaseY ω' (-n))..(blockBaseY ω' (-n + 1)), g t)
        simp_rw [hdiff]
        exact (hG_cont.measurable.comp (measurable_blockBaseY (-n + 1))).sub
          (hG_cont.measurable.comp (measurable_blockBaseY (-n)))
      exact Measurable.ite (measurableSet_eval_zero false) (hbranch false) (hbranch true)
    refine Integrable.of_bound hJ_meas.aestronglyMeasurable (hB * (18 * ((2 / L) * R))) (ae_of_all _ (fun ω => ?_))
    unfold J
    calc ‖∫ y0 in Set.Ico (0 : ℝ) (blockHeight (ω 0)), blockChordSumAt ω y0 R n‖
        ≤ (18 * ((2 / L) * R)) * (volume (Set.Ico (0 : ℝ) (blockHeight (ω 0)))).toReal := by
          have h1 := norm_setIntegral_le_of_norm_le_const
            (s := Set.Ico (0 : ℝ) (blockHeight (ω 0))) (μ := volume)
            (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
            (C := 18 * ((2 / L) * R)) (fun y0 _ => hchord_bnd ω y0 n)
          simpa [measureReal_def, mul_comm] using h1
      _ ≤ hB * (18 * ((2 / L) * R)) := by
          rw [Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (blockHeight_pos _).le, mul_comm]
          have hL := L_pos
          exact mul_le_mul_of_nonneg_right (blockHeight_le_hB _) (by positivity)
  rw [integral_finsetSum _ (fun n _ => hJ_int n)]
  -- Shift each term `n` by `shiftSeq (-n)`
  have hshift_term : ∀ n ∈ Finset.Ico (-(M' : ℤ)) (M' : ℤ),
      ∫ ω, J n ω ∂iidSeqMeasure =
      ∫ ω', (∫ t in (blockBaseY ω' (-n))..(blockBaseY ω' (-n + 1)),
        ((blockCellSites ω' 0 0).map (fun i => chordLen R ((sitePos ω' i).2 - t))).sum) ∂iidSeqMeasure := by
    intro n _
    have hmp := iidSeqMeasure_shift_measurePreserving (-n)
    have hmap := MeasureTheory.integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact (hJ_int n).aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    rw [hmap]
    exact integral_congr_ae (ae_of_all _ (hJ_shift n))
  rw [Finset.sum_congr rfl hshift_term]
  -- Swap sum back inside `∫ ω'`
  have hJ_int' : ∀ n : ℤ, Integrable (fun ω' => J n (shiftSeq (-n) ω')) iidSeqMeasure := fun n => by
    have hmp := iidSeqMeasure_shift_measurePreserving (-n)
    have hint_map : Integrable (J n) (iidSeqMeasure.map (shiftSeq (-n))) := by
      rw [hmp.map_eq]; exact hJ_int n
    exact (integrable_map_measure hint_map.aestronglyMeasurable hmp.measurable.aemeasurable).mp hint_map
  have hsum_back :
      ∑ n ∈ Finset.Ico (-(M' : ℤ)) (M' : ℤ),
        ∫ ω', (∫ t in (blockBaseY ω' (-n))..(blockBaseY ω' (-n + 1)),
          ((blockCellSites ω' 0 0).map (fun i => chordLen R ((sitePos ω' i).2 - t))).sum) ∂iidSeqMeasure =
      ∫ ω', (∑ n ∈ Finset.Ico (-(M' : ℤ)) (M' : ℤ),
        ∫ t in (blockBaseY ω' (-n))..(blockBaseY ω' (-n + 1)),
          ((blockCellSites ω' 0 0).map (fun i => chordLen R ((sitePos ω' i).2 - t))).sum) ∂iidSeqMeasure := by
    have h1 : ∀ n : ℤ, ∀ ω' : ℤ → Bool,
        ∫ t in (blockBaseY ω' (-n))..(blockBaseY ω' (-n + 1)),
          ((blockCellSites ω' 0 0).map (fun i => chordLen R ((sitePos ω' i).2 - t))).sum =
        J n (shiftSeq (-n) ω') := fun n ω' => (hJ_shift n ω').symm
    simp_rw [h1]
    exact (integral_finsetSum _ (fun n _ => hJ_int' n)).symm
  rw [hsum_back]
  -- Telescope the interval integrals over `n ∈ Ico (-M') M'` for each fixed `ω'`!
  have htele_ω : ∀ ω' : ℤ → Bool,
      ∑ n ∈ Finset.Ico (-(M' : ℤ)) (M' : ℤ),
        ∫ t in (blockBaseY ω' (-n))..(blockBaseY ω' (-n + 1)),
          ((blockCellSites ω' 0 0).map (fun i => chordLen R ((sitePos ω' i).2 - t))).sum =
      ((2 * blockH (ω' 0) : ℕ) : ℝ) * (Real.pi * R ^ 2 / L) := by
    intro ω'
    let g : ℝ → ℝ := fun t => ((blockCellSites ω' 0 0).map (fun i => chordLen R ((sitePos ω' i).2 - t))).sum
    have hg_cont : Continuous g := hchord_cont ω' 0
    -- Reindex `k = -n ∈ Ico (-(M' - 1)) (M' + 1)`
    have hreindex : ∑ n ∈ Finset.Ico (-(M' : ℤ)) (M' : ℤ),
        ∫ t in (blockBaseY ω' (-n))..(blockBaseY ω' (-n + 1)), g t =
        ∑ k ∈ Finset.Ico (-(M' : ℤ) + 1) ((M' : ℤ) + 1),
          ∫ t in (blockBaseY ω' k)..(blockBaseY ω' (k + 1)), g t := by
      refine Finset.sum_bij (fun (n : ℤ) _ => -n) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro a _ b _ h; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; exact ⟨-k, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro n _; rfl
    rw [hreindex]
    have htele : ∀ d : ℕ, ∀ a : ℤ,
        ∑ k ∈ Finset.Ico a (a + (d : ℤ)), ∫ t in (blockBaseY ω' k)..(blockBaseY ω' (k + 1)), g t =
        ∫ t in (blockBaseY ω' a)..(blockBaseY ω' (a + (d : ℤ))), g t := by
      intro d
      induction d with
      | zero => intro a; simp
      | succ d ih =>
        intro a
        have hstep : a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 := by push_cast; ring
        have hIco : Finset.Ico a ((a + (d : ℤ)) + 1) =
            insert (a + (d : ℤ)) (Finset.Ico a (a + (d : ℤ))) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hstep, hIco, Finset.sum_insert (by simp), ih a, add_comm]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
    have hcast : (-(M' : ℤ) + 1) + ((2 * M' : ℕ) : ℤ) = (M' : ℤ) + 1 := by push_cast; ring
    rw [← hcast, htele (2 * M') (-(M' : ℤ) + 1), hcast]
    -- Now evaluate `∫ t in Y_{-M'+1}..Y_{M'+1}, g t` layer by layer!
    have hlo_A : blockBaseY ω' (-(M' : ℤ) + 1) ≤ -R := by
      have h1 := blockBaseY_add_nat_ge ω' (-(M' : ℤ) + 1) (M' - 1)
      have h2 : (-(M' : ℤ) + 1) + ((M' - 1 : ℕ) : ℤ) = 0 := by
        have hM4 : 4 ≤ M' := by unfold M' statWindowBlocks; omega
        omega
      rw [h2, blockBaseY_zero, zero_sub] at h1
      have h3 : (R + hB) / hA + 3 ≤ ((M' - 1 : ℕ) : ℝ) := by
        have hM4 : 4 ≤ M' := by unfold M' statWindowBlocks; omega
        have hc : (R + hB) / hA ≤ (Nat.ceil ((R + hB) / hA) : ℝ) := Nat.le_ceil _
        have hcastM : ((M' - 1 : ℕ) : ℝ) = (Nat.ceil ((R + hB) / hA) : ℝ) + 3 := by
          unfold M' statWindowBlocks; push_cast; ring
        linarith
      have h4 : R + hB + 3 * hA ≤ ((M' - 1 : ℕ) : ℝ) * hA :=
        (div_le_iff₀ hA_pos).mp (show (R + hB + 3 * hA) / hA ≤ ((M' - 1 : ℕ) : ℝ) by
          rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hA_pos)]; exact h3)
      linarith [hA_pos, hB_pos]
    have hhi_B : hB + R ≤ blockBaseY ω' ((M' : ℤ) + 1) := by
      have h1 := blockBaseY_add_nat_ge ω' 0 (M' + 1)
      simp only [zero_add, blockBaseY_zero, sub_zero] at h1
      have h2 : (R + hB) / hA ≤ ((M' + 1 : ℕ) : ℝ) := by
        have hc : (R + hB) / hA ≤ (Nat.ceil ((R + hB) / hA) : ℝ) := Nat.le_ceil _
        have hcastM : ((M' + 1 : ℕ) : ℝ) = (Nat.ceil ((R + hB) / hA) : ℝ) + 5 := by
          unfold M' statWindowBlocks; push_cast; ring
        linarith
      have h3 : R + hB ≤ ((M' + 1 : ℕ) : ℝ) * hA := (div_le_iff₀ hA_pos).mp h2
      have hcastZ : (((M' + 1 : ℕ) : ℤ)) = (M' : ℤ) + 1 := by push_cast; ring
      rw [hcastZ] at h1; linarith
    have hlist_int : ∀ l : List (Site ω'),
        (∀ i ∈ l, 0 ≤ (sitePos ω' i).2 ∧ (sitePos ω' i).2 ≤ hB) →
        ∫ t in (blockBaseY ω' (-(M' : ℤ) + 1))..(blockBaseY ω' ((M' : ℤ) + 1)),
          (l.map (fun i => chordLen R ((sitePos ω' i).2 - t))).sum =
        (l.length : ℝ) * (Real.pi * R ^ 2 / L) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have ha_cont : Continuous (fun u : ℝ => chordLen R ((sitePos ω' a).2 - u)) := by
          unfold chordLen
          exact continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.sub ((continuous_const.sub continuous_id).pow 2)).max continuous_const))
        have ht_cont : Continuous (fun u : ℝ => (t.map (fun i => chordLen R ((sitePos ω' i).2 - u))).sum) := by
          clear ih hl
          induction t with
          | nil => simp; exact continuous_const
          | cons b t' ih' =>
            simp only [List.map_cons, List.sum_cons]
            have hb_cont : Continuous (fun u : ℝ => chordLen R ((sitePos ω' b).2 - u)) := by
              unfold chordLen
              exact continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.sub ((continuous_const.sub continuous_id).pow 2)).max continuous_const))
            exact hb_cont.add ih'
        rw [intervalIntegral.integral_add (ha_cont.intervalIntegrable _ _) (ht_cont.intervalIntegrable _ _)]
        have ha_y := hl a (List.mem_cons_self ..)
        have ha_val := integral_chordLen_eq R (sitePos ω' a).2
          (blockBaseY ω' (-(M' : ℤ) + 1)) (blockBaseY ω' ((M' : ℤ) + 1)) hR
          (by linarith [ha_y.1, hlo_A]) (by linarith [ha_y.2, hhi_B])
        rw [ha_val, ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]
        ring
    have hcell_y : ∀ i ∈ blockCellSites ω' 0 0, 0 ≤ (sitePos ω' i).2 ∧ (sitePos ω' i).2 ≤ hB := by
      intro i hi
      have hib : i.blk = 0 := by
        unfold blockCellSites at hi
        simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi
        rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      have hy := sitePos_y_in_block ω' i
      rw [hib, blockBaseY_zero, zero_add, show (1 : ℤ) = 0 + 1 by rfl, blockBaseY_succ, blockBaseY_zero, zero_add] at hy
      exact ⟨hy.1, le_trans (le_of_lt hy.2) (blockHeight_le_hB _)⟩
    have hlen : ((blockCellSites ω' 0 0).length : ℝ) = ((2 * blockH (ω' 0) : ℕ) : ℝ) := by
      unfold blockCellSites; simp; ring
    change ∫ t in (blockBaseY ω' (-(M' : ℤ) + 1))..(blockBaseY ω' ((M' : ℤ) + 1)),
      ((blockCellSites ω' 0 0).map (fun i => chordLen R ((sitePos ω' i).2 - t))).sum = _
    rw [hlist_int (blockCellSites ω' 0 0) hcell_y, hlen]
  simp_rw [htele_ω, integral_mul_const]
  -- Evaluate `∫ ω', ((2 * blockH (ω' 0) : ℕ) : ℝ) ∂iidSeqMeasure = 15`
  have h15 : ∫ ω' : ℤ → Bool, ((2 * blockH (ω' 0) : ℕ) : ℝ) ∂iidSeqMeasure = 15 := by
    have hcomp : ∫ ω' : ℤ → Bool, ((2 * blockH (ω' 0) : ℕ) : ℝ) ∂iidSeqMeasure =
        ∫ b : Bool, ((2 * blockH b : ℕ) : ℝ) ∂bernHalf := by
      have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ => bernHalf) (0 : ℤ)
      have hmap := MeasureTheory.integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact (measurable_of_countable (fun b : Bool => ((2 * blockH b : ℕ) : ℝ))).aestronglyMeasurable)
      rw [hmp.map_eq] at hmap
      exact hmap.symm
    rw [hcomp, integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_bool, measureReal_def, bernHalf_singleton_false, bernHalf_singleton_true,
      blockH, smul_eq_mul]
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]; norm_num
  rw [h15]
  unfold statNormConst rhoBarRun
  have hden : hA + hB ≠ 0 := ne_of_gt (add_pos hA_pos hB_pos)
  field_simp [L_ne_zero, hden]; ring

/-! ### 5. Shifted bit-flip sensitivity and cubic variance lower bound `Ω(R³)` -/

private lemma blockChordSumAt_eq_shift (ω₁ ω₂ : ℤ → Bool) (y0 R c : ℝ) (n : ℤ)
    (hω : ω₁ n = ω₂ n) (hY : blockBaseY ω₁ n = blockBaseY ω₂ n + c) :
    blockChordSumAt ω₁ y0 R n =
    ((blockCellSites ω₂ n 0).map (fun i => chordLen R ((sitePos ω₂ i).2 - y0 + c))).sum := by
  unfold blockChordSumAt blockCellSites
  simp only [List.map_append, List.sum_append, List.map_map]
  have hH : blockH (ω₁ n) = blockH (ω₂ n) := congrArg blockH hω
  have hlc : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f₁ : Fin m₁ → ℝ) (f₂ : Fin m₂ → ℝ),
      (∀ (k : ℕ) (h1 : k < m₁) (h2 : k < m₂), f₁ ⟨k, h1⟩ = f₂ ⟨k, h2⟩) →
      ((List.finRange m₁).map f₁).sum = ((List.finRange m₂).map f₂).sum := by
    intro m₁ m₂ hm f₁ f₂ hf; subst hm
    congr 1; apply List.map_congr_left; intro k _; exact hf k.val k.isLt k.isLt
  congr 1
  · refine hlc hH _ _ (fun k _ _ => ?_)
    dsimp only [Function.comp_apply]; unfold sitePos
    simp only [Bool.false_eq_true, ↓reduceIte, hY]; congr 1; ring
  · refine hlc hH _ _ (fun k _ _ => ?_)
    dsimp only [Function.comp_apply]; unfold sitePos
    simp only [↓reduceIte, hY, hω]; congr 1; ring

set_option maxHeartbeats 800000 in
/-- **Uniform shifted bit-flip sensitivity**: for `R ≥ 10⁸`, any `ω : ℤ → Bool`, any
`y₀ ∈ [0, blockHeight (ω 0))`, and any block `1 ≤ j ≤ ⌊R / (2 hB)⌋`, flipping `ω j` from
`false` (Block A) to `true` (Block B) increases `horizAvgBallCountAt ω y₀ R` by at least `R / 4`,
with the exact same constant as the unshifted lemma `horizAvgBallCount_flip_ge`. -/
lemma horizAvgBallCountAt_flip_ge (R : ℝ) (hR : 100000000 ≤ R)
    (ω : ℤ → Bool) (y0 : ℝ) (hy0_lo : 0 ≤ y0) (hy0_hi : y0 < blockHeight (ω 0))
    (j : ℕ) (hj1 : 1 ≤ j) (hj_hB : (j : ℝ) * hB ≤ R / 2) :
    R / 4 ≤ horizAvgBallCountAt (Function.update ω (j : ℤ) true) y0 R -
            horizAvgBallCountAt (Function.update ω (j : ℤ) false) y0 R := by
  set M := statWindowBlocks R
  set ωT := Function.update ω (j : ℤ) true
  set ωF := Function.update ω (j : ℤ) false
  have hR0 : 0 ≤ R := by linarith
  have hhA4 : 4 < hA := stat_hA_gt_four
  have hhB6 : 6 < hB := stat_hB_gt_six
  have hhB7 : hB < 7 := stat_hB_lt_seven
  have hL2 : 2 < L := by unfold L; linarith [s7_bounds.1]
  have hL3 : L < 3 := by unfold L; linarith [s7_bounds.2]
  have hy0_hB : y0 ≤ hB := le_trans (le_of_lt hy0_hi) (blockHeight_le_hB _)
  have hj_lt_M : j < M := by
    have h1 : (Nat.ceil ((R + hB) / hA) : ℝ) + 4 = (M : ℝ) := by unfold M statWindowBlocks; push_cast; ring
    have h2 : (R + hB) / hA ≤ (Nat.ceil ((R + hB) / hA) : ℝ) := Nat.le_ceil _
    have h3 : (j : ℝ) < (M : ℝ) := by
      have : (j : ℝ) * hA ≤ (j : ℝ) * hB := mul_le_mul_of_nonneg_left (le_of_lt hA_lt_hB) (Nat.cast_nonneg _)
      have : (j : ℝ) ≤ R / (2 * hA) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      have : R / (2 * hA) ≤ (R + hB) / hA := by
        rw [div_le_div_iff₀ (by linarith) hA_pos]; nlinarith [hB_pos, hR0]
      linarith
    exact_mod_cast h3
  set Δh : ℝ := hB - hA
  have hΔh_pos : 0 < Δh := sub_pos.mpr hA_lt_hB
  have hΔh_lt3 : Δh < 3 := by unfold Δh; linarith
  have hω_eq_ne : ∀ n : ℤ, n ≠ (j : ℤ) → ωT n = ωF n := fun n hne => by
    simp [ωT, ωF, Function.update_of_ne hne]
  have hωT_j : ωT (j : ℤ) = true := Function.update_self (j : ℤ) true ω
  have hωF_j : ωF (j : ℤ) = false := Function.update_self (j : ℤ) false ω
  have hωF_0 : ωF 0 = ω 0 := Function.update_of_ne (by omega : (0 : ℤ) ≠ (j : ℤ)) false ω
  have hY_le : ∀ n : ℤ, n ≤ (j : ℤ) → blockBaseY ωT n = blockBaseY ωF n := by
    intro n hn
    cases n with
    | ofNat k =>
      have hk : k ≤ j := Int.ofNat_le.mp hn
      clear hn
      induction k with
      | zero => change blockBaseY ωT 0 = blockBaseY ωF 0; rw [blockBaseY_zero, blockBaseY_zero]
      | succ k ih =>
        have hc : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
        have hne : Int.ofNat k ≠ (j : ℤ) := by change (k : ℤ) ≠ (j : ℤ); omega
        rw [hc, blockBaseY_succ, blockBaseY_succ, ih (by omega), hω_eq_ne _ hne]
    | negSucc k =>
      clear hn
      induction k with
      | zero =>
        have h1 : Int.negSucc 0 = (0 : ℤ) - 1 := rfl
        rw [h1, blockBaseY_pred, blockBaseY_pred, blockBaseY_zero, blockBaseY_zero, hω_eq_ne _ (by omega)]
      | succ k ih =>
        have h1 : Int.negSucc (k + 1) = Int.negSucc k - 1 := by omega
        rw [h1, blockBaseY_pred, blockBaseY_pred, ih, hω_eq_ne _ (by omega)]
  have hY_gt : ∀ n : ℤ, (j : ℤ) < n → blockBaseY ωT n = blockBaseY ωF n + Δh := by
    intro n hn
    obtain ⟨d, hd⟩ := Int.exists_add_of_le (show (j : ℤ) + 1 ≤ n by omega)
    rw [hd]; clear hd hn
    induction d with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      rw [blockBaseY_succ, blockBaseY_succ, hY_le _ le_rfl, hωT_j, hωF_j]
      change blockBaseY ωF (j : ℤ) + hB = blockBaseY ωF (j : ℤ) + hA + (hB - hA); ring
    | succ d ih =>
      have hc : (j : ℤ) + 1 + ↑(d + 1) = ((j : ℤ) + 1 + ↑d) + 1 := by push_cast; ring
      rw [hc, blockBaseY_succ, blockBaseY_succ, ih, hω_eq_ne _ (by omega)]; ring
  rw [horizAvgBallCountAt_eq_sum_chords ωT y0 R hR0 hy0_lo hy0_hB M le_rfl,
      horizAvgBallCountAt_eq_sum_chords ωF y0 R hR0 hy0_lo hy0_hB M le_rfl,
      ← Finset.sum_sub_distrib]
  have hdiff_lt : ∀ n : ℤ, n < (j : ℤ) → blockChordSumAt ωT y0 R n - blockChordSumAt ωF y0 R n = 0 := by
    intro n hn
    have hωn := hω_eq_ne n (ne_of_lt hn)
    have hYn : blockBaseY ωT n = blockBaseY ωF n + 0 := by rw [add_zero]; exact hY_le n (le_of_lt hn)
    have h1 : blockChordSumAt ωT y0 R n = blockChordSumAt ωF y0 R n := by
      rw [blockChordSumAt_eq_shift ωT ωF y0 R 0 n hωn hYn]; simp only [add_zero]; rfl
    linarith only [h1]
  have hsplit_sum :
      ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), (blockChordSumAt ωT y0 R n - blockChordSumAt ωF y0 R n) =
      (blockChordSumAt ωT y0 R (j : ℤ) - blockChordSumAt ωF y0 R (j : ℤ)) -
      ∑ n ∈ Finset.Ico ((j : ℤ) + 1) (M : ℤ), (blockChordSumAt ωF y0 R n - blockChordSumAt ωT y0 R n) := by
    have hU1 : Finset.Ico (-(M : ℤ)) (M : ℤ) =
        Finset.Ico (-(M : ℤ)) (j : ℤ) ∪ insert (j : ℤ) (Finset.Ico ((j : ℤ) + 1) (M : ℤ)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
    have hD1 : Disjoint (Finset.Ico (-(M : ℤ)) (j : ℤ))
        (insert (j : ℤ) (Finset.Ico ((j : ℤ) + 1) (M : ℤ))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Ico, Finset.mem_insert] at hx1 hx2; omega
    rw [hU1, Finset.sum_union hD1, Finset.sum_insert (by simp),
        Finset.sum_eq_zero (fun n hn => hdiff_lt n (Finset.mem_Ico.mp hn).2), zero_add]
    have hneg : ∑ n ∈ Finset.Ico ((j : ℤ) + 1) (M : ℤ), (blockChordSumAt ωT y0 R n - blockChordSumAt ωF y0 R n) =
        -∑ n ∈ Finset.Ico ((j : ℤ) + 1) (M : ℤ), (blockChordSumAt ωF y0 R n - blockChordSumAt ωT y0 R n) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro n _; ring
    linarith
  rw [hsplit_sum]
  -- Key shifted base elevation `Yj := blockBaseY ωF j - y0 ∈ (0, R / 2]`!
  set Yj : ℝ := blockBaseY ωF (j : ℤ) - y0
  have hYj_nonneg : 0 ≤ Yj := by
    have h1 : blockBaseY ωF 1 ≤ blockBaseY ωF (j : ℤ) := blockBaseY_mono ωF (by omega)
    have h2 : blockBaseY ωF 1 = blockHeight (ω 0) := by
      rw [show (1 : ℤ) = 0 + 1 by rfl, blockBaseY_succ, blockBaseY_zero, zero_add, hωF_0]
    unfold Yj; linarith
  have hYj_le : Yj ≤ R / 2 := by
    have h1 := blockBaseY_add_nat_le ωF 0 j
    simp only [zero_add, blockBaseY_zero, sub_zero] at h1
    unfold Yj; linarith
  have hlist_sum_le : ∀ {α : Type} (l : List α) (f : α → ℝ) (C : ℝ),
      (∀ x ∈ l, f x ≤ C) → (l.map f).sum ≤ (l.length : ℝ) * C := by
    intro α l f C h
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
  -- Part A: Lower bound on flipped block `j`
  have hblk_j :
      6 * chordLen R Yj - 18 * (chordLen R Yj - chordLen R (Yj + hB)) ≤
      blockChordSumAt ωT y0 R (j : ℤ) - blockChordSumAt ωF y0 R (j : ℤ) := by
    have hlist_bounds : ∀ (ω' : ℤ → Bool) (n : ℤ) (lo hi : ℝ),
        (∀ i ∈ blockCellSites ω' n 0, lo ≤ chordLen R ((sitePos ω' i).2 - y0) ∧
          chordLen R ((sitePos ω' i).2 - y0) ≤ hi) →
        ((2 * blockH (ω' n) : ℕ) : ℝ) * lo ≤ blockChordSumAt ω' y0 R n ∧
        blockChordSumAt ω' y0 R n ≤ ((2 * blockH (ω' n) : ℕ) : ℝ) * hi := by
      intro ω' n lo hi h
      have hlen : ((blockCellSites ω' n 0).length : ℝ) = ((2 * blockH (ω' n) : ℕ) : ℝ) := by
        unfold blockCellSites; simp; ring
      have haux : ∀ (l : List (Site ω')),
          (∀ i ∈ l, lo ≤ chordLen R ((sitePos ω' i).2 - y0) ∧ chordLen R ((sitePos ω' i).2 - y0) ≤ hi) →
          (l.length : ℝ) * lo ≤ (l.map (fun i => chordLen R ((sitePos ω' i).2 - y0))).sum ∧
          (l.map (fun i => chordLen R ((sitePos ω' i).2 - y0))).sum ≤ (l.length : ℝ) * hi := by
        intro l hl; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
          have ha := hl a (List.mem_cons_self ..)
          have ht := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
          constructor <;> linarith
      have := haux (blockCellSites ω' n 0) h
      unfold blockChordSumAt; rwa [hlen] at this
    have hT_ge : 18 * chordLen R (Yj + hB) ≤ blockChordSumAt ωT y0 R (j : ℤ) := by
      have h := (hlist_bounds ωT (j : ℤ) (chordLen R (Yj + hB)) (chordLen R Yj) (fun i hi => by
        have hy := sitePos_y_in_block ωT i
        have hib : i.blk = (j : ℤ) := by
          unfold blockCellSites at hi
          simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi
          rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        rw [hib, blockBaseY_succ, hY_le _ le_rfl, hωT_j] at hy
        change blockBaseY ωF (j : ℤ) ≤ (sitePos ωT i).2 ∧ (sitePos ωT i).2 < blockBaseY ωF (j : ℤ) + hB at hy
        exact ⟨chordLen_antitoneOn R (Set.mem_Ici.mpr (by unfold Yj at hYj_nonneg; linarith only [hYj_nonneg, hy.1]))
                 (Set.mem_Ici.mpr (by linarith only [hYj_nonneg, hB_pos])) (by unfold Yj; linarith only [hy.2]),
               chordLen_antitoneOn R (Set.mem_Ici.mpr hYj_nonneg)
                 (Set.mem_Ici.mpr (by unfold Yj at hYj_nonneg; linarith only [hYj_nonneg, hy.1]))
                 (by unfold Yj; linarith only [hy.1])⟩)).1
      rw [hωT_j] at h; unfold blockH at h; norm_num at h; exact h
    have hF_le : blockChordSumAt ωF y0 R (j : ℤ) ≤ 12 * chordLen R Yj := by
      have h := (hlist_bounds ωF (j : ℤ) (chordLen R (Yj + hA)) (chordLen R Yj) (fun i hi => by
        have hy := sitePos_y_in_block ωF i
        have hib : i.blk = (j : ℤ) := by
          unfold blockCellSites at hi
          simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi
          rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        rw [hib, blockBaseY_succ, hωF_j] at hy
        change blockBaseY ωF (j : ℤ) ≤ (sitePos ωF i).2 ∧ (sitePos ωF i).2 < blockBaseY ωF (j : ℤ) + hA at hy
        exact ⟨chordLen_antitoneOn R (Set.mem_Ici.mpr (by unfold Yj at hYj_nonneg; linarith only [hYj_nonneg, hy.1]))
                 (Set.mem_Ici.mpr (by linarith only [hYj_nonneg, hA_pos])) (by unfold Yj; linarith only [hy.2]),
               chordLen_antitoneOn R (Set.mem_Ici.mpr hYj_nonneg)
                 (Set.mem_Ici.mpr (by unfold Yj at hYj_nonneg; linarith only [hYj_nonneg, hy.1]))
                 (by unfold Yj; linarith only [hy.1])⟩)).2
      rw [hωF_j] at h; unfold blockH at h; norm_num at h; exact h
    linarith only [hT_ge, hF_le]
  -- Part B: Upper bound on shifted blocks `n ∈ Ico (j+1) M` (same integral telescoping on `Y_n - y0`!)
  have hshift_upper :
      ∑ n ∈ Finset.Ico ((j : ℤ) + 1) (M : ℤ), (blockChordSumAt ωF y0 R n - blockChordSumAt ωT y0 R n) ≤
      (18 / hB) * Δh * chordLen R Yj + 500 * Real.sqrt R := by
    have hblk_diff : ∀ n : ℤ, (j : ℤ) < n →
        blockChordSumAt ωF y0 R n - blockChordSumAt ωT y0 R n =
        ((blockCellSites ωF n 0).map (fun i =>
          chordLen R ((sitePos ωF i).2 - y0) - chordLen R ((sitePos ωF i).2 - y0 + Δh))).sum := by
      intro n hn
      have hωn := hω_eq_ne n (ne_of_gt hn)
      have hYn := hY_gt n hn
      rw [blockChordSumAt_eq_shift ωT ωF y0 R Δh n hωn hYn]; unfold blockChordSumAt
      have hsub_list : ∀ (l : List (Site ωF)) (f1 f2 : Site ωF → ℝ),
          (l.map f1).sum - (l.map f2).sum = (l.map (fun i => f1 i - f2 i)).sum := by
        intro l f1 f2; induction l with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons]; linarith
      exact hsub_list _ _ _
    let Ys : ℤ → ℝ := fun n => blockBaseY ωF n - y0
    have hYs_succ : ∀ n : ℤ, Ys (n + 1) = Ys n + blockHeight (ωF n) := fun n => by
      unfold Ys; rw [blockBaseY_succ]; ring
    have hYs_mono : ∀ {a b : ℤ}, a ≤ b → Ys a ≤ Ys b := fun hab => by
      unfold Ys; linarith [blockBaseY_mono ωF hab]
    have hcut_ex : ∃ ncut : ℤ, (j : ℤ) + 1 ≤ ncut ∧ ncut ≤ (M : ℤ) ∧
        (∀ n : ℤ, (j : ℤ) + 1 ≤ n → n < ncut → Ys (n + 1) + hB + Δh ≤ R) ∧
        (ncut < (M : ℤ) → R < Ys (ncut + 1) + hB + Δh) := by
      have hwalk : ∀ d : ℕ, ∀ a : ℤ, (j : ℤ) + 1 ≤ a →
          (∀ n : ℤ, (j : ℤ) + 1 ≤ n → n < a → Ys (n + 1) + hB + Δh ≤ R) →
          ∃ ncut : ℤ, a ≤ ncut ∧ ncut ≤ a + d ∧
            (∀ n : ℤ, (j : ℤ) + 1 ≤ n → n < ncut → Ys (n + 1) + hB + Δh ≤ R) ∧
            (ncut < a + d → R < Ys (ncut + 1) + hB + Δh) := by
        intro d
        induction d with
        | zero => intro a _ h; exact ⟨a, le_rfl, by omega, h, fun hlt => by omega⟩
        | succ d ih =>
          intro a ha h
          by_cases hstep : Ys (a + 1) + hB + Δh ≤ R
          · have hnext : ∀ n : ℤ, (j : ℤ) + 1 ≤ n → n < a + 1 → Ys (n + 1) + hB + Δh ≤ R := by
              intro n hn1 hn2
              rcases lt_or_eq_of_le (show n ≤ a by omega) with hlt | rfl
              · exact h n hn1 hlt
              · exact hstep
            obtain ⟨ncut, h1, h2, h3, h4⟩ := ih (a + 1) (by omega) hnext
            exact ⟨ncut, by omega, by omega, h3, fun hlt => h4 (by omega)⟩
          · exact ⟨a, le_rfl, by omega, h, fun _ => not_le.mp hstep⟩
      have hcast : ((j : ℤ) + 1) + ↑(M - (j + 1)) = (M : ℤ) := by omega
      obtain ⟨ncut, h1, h2, h3, h4⟩ := hwalk (M - (j + 1)) ((j : ℤ) + 1) le_rfl (fun _ h1 h2 => by omega)
      rw [hcast] at h2 h4
      exact ⟨ncut, h1, h2, h3, h4⟩
    rcases hcut_ex with ⟨ncut, hncut_lo, hncut_hi, hbulk_cond, htail_cond⟩
    have hU : Finset.Ico ((j : ℤ) + 1) (M : ℤ) =
        Finset.Ico ((j : ℤ) + 1) ncut ∪ Finset.Ico ncut (M : ℤ) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hD : Disjoint (Finset.Ico ((j : ℤ) + 1) ncut) (Finset.Ico ncut (M : ℤ)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hU, Finset.sum_union hD]
    have hcont_chord : Continuous (chordLen R) := by
      unfold chordLen
      exact continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.sub (continuous_pow 2)).max continuous_const))
    have hratio : ∀ b : Bool, ((2 * blockH b : ℕ) : ℝ) / blockHeight b ≤ 18 / hB := by
      intro b; cases b
      · change (12 : ℝ) / hA ≤ 18 / hB
        rw [div_le_div_iff₀ hA_pos hB_pos, hA_eq, hB_eq]
        rw [show (12 : ℝ) * (s3 * (7 + 2 * s2) / s7) = (12 * s3 * (7 + 2 * s2)) / s7 by ring,
            show (18 : ℝ) * (s3 * (4 + 2 * s2) / s7) = (18 * s3 * (4 + 2 * s2)) / s7 by ring,
            div_le_div_iff_of_pos_right s7_pos]
        nlinarith only [s2_bounds.1, s3_pos]
      · change (18 : ℝ) / hB ≤ 18 / hB; exact le_rfl
    have hbulk_block : ∀ n ∈ Finset.Ico ((j : ℤ) + 1) ncut,
        blockChordSumAt ωF y0 R n - blockChordSumAt ωT y0 R n ≤
        (18 / hB) * ∫ t in (Ys n)..(Ys (n + 1)),
          (chordLen R (t + hB) - chordLen R (t + hB + Δh)) := by
      intro n hn
      simp only [Finset.mem_Ico] at hn
      rw [hblk_diff n (by omega)]
      have hYn_ge : 0 ≤ Ys n := le_trans hYj_nonneg (hYs_mono (by omega))
      have hcond := hbulk_cond n hn.1 hn.2
      have hpt_le : ∀ i ∈ blockCellSites ωF n 0,
          chordLen R ((sitePos ωF i).2 - y0) - chordLen R ((sitePos ωF i).2 - y0 + Δh) ≤
          chordLen R (Ys (n + 1)) - chordLen R (Ys (n + 1) + Δh) := by
        intro i hi
        have hib : i.blk = n := by
          unfold blockCellSites at hi
          simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi
          rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        have hy := sitePos_y_in_block ωF i; rw [hib] at hy
        exact chordLen_diff_mono (le_of_lt hΔh_pos)
          (by unfold Ys at hYn_ge; linarith only [hYn_ge, hy.1])
          (by unfold Ys; linarith only [hy.2]) (by linarith [hB_pos])
      have hlist_le : ((blockCellSites ωF n 0).map (fun i =>
            chordLen R ((sitePos ωF i).2 - y0) - chordLen R ((sitePos ωF i).2 - y0 + Δh))).sum ≤
          ((2 * blockH (ωF n) : ℕ) : ℝ) *
            (chordLen R (Ys (n + 1)) - chordLen R (Ys (n + 1) + Δh)) := by
        have hlen : ((blockCellSites ωF n 0).length : ℝ) = ((2 * blockH (ωF n) : ℕ) : ℝ) := by
          unfold blockCellSites; simp; ring
        have := hlist_sum_le (blockCellSites ωF n 0)
          (fun i => chordLen R ((sitePos ωF i).2 - y0) - chordLen R ((sitePos ωF i).2 - y0 + Δh))
          (chordLen R (Ys (n + 1)) - chordLen R (Ys (n + 1) + Δh)) hpt_le
        rwa [hlen] at this
      have hint_ge :
          blockHeight (ωF n) * (chordLen R (Ys (n + 1)) - chordLen R (Ys (n + 1) + Δh)) ≤
          ∫ t in (Ys n)..(Ys (n + 1)), (chordLen R (t + hB) - chordLen R (t + hB + Δh)) := by
        have hlo_le_hi : Ys n ≤ Ys (n + 1) := by rw [hYs_succ]; linarith [blockHeight_pos (ωF n)]
        have hci : IntervalIntegrable (fun t => chordLen R (t + hB) - chordLen R (t + hB + Δh))
            volume (Ys n) (Ys (n + 1)) :=
          ((hcont_chord.comp (continuous_id.add continuous_const)).sub
           (hcont_chord.comp ((continuous_id.add continuous_const).add continuous_const))).intervalIntegrable _ _
        have hconst_int : ∫ _t in (Ys n)..(Ys (n + 1)),
            (chordLen R (Ys (n + 1)) - chordLen R (Ys (n + 1) + Δh)) =
            blockHeight (ωF n) * (chordLen R (Ys (n + 1)) - chordLen R (Ys (n + 1) + Δh)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hYs_succ]; ring
        rw [← hconst_int]
        apply intervalIntegral.integral_mono_on hlo_le_hi intervalIntegrable_const hci
        intro t ht
        have htb : Ys (n + 1) ≤ t + hB := by rw [hYs_succ]; linarith [ht.1, blockHeight_le_hB (ωF n)]
        exact chordLen_diff_mono (le_of_lt hΔh_pos) (le_trans hYn_ge hlo_le_hi) htb (by linarith [ht.2])
      have hdiff_nonneg : 0 ≤ chordLen R (Ys (n + 1)) - chordLen R (Ys (n + 1) + Δh) := by
        have hYn1_ge : 0 ≤ Ys (n + 1) := by rw [hYs_succ]; linarith only [hYn_ge, blockHeight_pos (ωF n)]
        have hanti := chordLen_antitoneOn R (a := Ys (n + 1)) (b := Ys (n + 1) + Δh)
          (Set.mem_Ici.mpr hYn1_ge)
          (Set.mem_Ici.mpr (by linarith only [hYn1_ge, hΔh_pos])) (by linarith only [hΔh_pos])
        linarith only [hanti]
      calc _ ≤ ((2 * blockH (ωF n) : ℕ) : ℝ) * (chordLen R (Ys (n + 1)) - chordLen R (Ys (n + 1) + Δh)) := hlist_le
        _ = (((2 * blockH (ωF n) : ℕ) : ℝ) / blockHeight (ωF n)) *
              (blockHeight (ωF n) * (chordLen R (Ys (n + 1)) - chordLen R (Ys (n + 1) + Δh))) := by
            field_simp [ne_of_gt (blockHeight_pos (ωF n))]
        _ ≤ (18 / hB) * ∫ t in (Ys n)..(Ys (n + 1)), (chordLen R (t + hB) - chordLen R (t + hB + Δh)) :=
            mul_le_mul (hratio (ωF n)) hint_ge
              (mul_nonneg (le_of_lt (blockHeight_pos (ωF n))) hdiff_nonneg) (by positivity)
    have hbulk_sum :
        ∑ n ∈ Finset.Ico ((j : ℤ) + 1) ncut, (blockChordSumAt ωF y0 R n - blockChordSumAt ωT y0 R n) ≤
        (18 / hB) * Δh * chordLen R Yj := by
      refine le_trans (Finset.sum_le_sum hbulk_block) ?_
      rw [← Finset.mul_sum]
      set g_int : ℝ → ℝ := fun t => chordLen R (t + hB) - chordLen R (t + hB + Δh)
      have hg_cont : Continuous g_int :=
        (hcont_chord.comp (continuous_id.add continuous_const)).sub
        (hcont_chord.comp ((continuous_id.add continuous_const).add continuous_const))
      have htele_int :
          ∑ n ∈ Finset.Ico ((j : ℤ) + 1) ncut, ∫ t in (Ys n)..(Ys (n + 1)), g_int t =
          ∫ t in (Ys ((j : ℤ) + 1))..(Ys ncut), g_int t := by
        obtain ⟨d, hd⟩ := Int.exists_add_of_le hncut_lo
        rw [hd]; clear hd hncut_lo hncut_hi hbulk_cond htail_cond hU hD hbulk_block
        induction d with
        | zero => simp
        | succ d ih =>
          have hc : (j : ℤ) + 1 + ↑(d + 1) = ((j : ℤ) + 1 + ↑d) + 1 := by push_cast; ring
          have hIco : Finset.Ico ((j : ℤ) + 1) (((j : ℤ) + 1 + ↑d) + 1) =
              insert ((j : ℤ) + 1 + ↑d) (Finset.Ico ((j : ℤ) + 1) ((j : ℤ) + 1 + ↑d)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hc, hIco, Finset.sum_insert (by simp), ih, add_comm]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      rw [htele_int]
      set a := Ys ((j : ℤ) + 1)
      set b := Ys ncut
      have hshift_eq : ∫ t in a..b, g_int t =
          (∫ u in (a + hB)..(a + hB + Δh), chordLen R u) -
          (∫ u in (b + hB)..(b + hB + Δh), chordLen R u) := by
        have h1 : ∫ t in a..b, g_int t =
            (∫ t in a..b, chordLen R (t + hB)) - (∫ t in a..b, chordLen R (t + (hB + Δh))) := by
          unfold g_int; simp_rw [add_assoc]
          exact intervalIntegral.integral_sub
            ((hcont_chord.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
            ((hcont_chord.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
        rw [h1, intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right]
        have hadd1 := intervalIntegral.integral_add_adjacent_intervals
          (hcont_chord.intervalIntegrable (μ := volume) (a + hB) (a + hB + Δh))
          (hcont_chord.intervalIntegrable (μ := volume) (a + hB + Δh) (b + hB + Δh))
        have hadd2 := intervalIntegral.integral_add_adjacent_intervals
          (hcont_chord.intervalIntegrable (μ := volume) (a + hB) (b + hB))
          (hcont_chord.intervalIntegrable (μ := volume) (b + hB) (b + hB + Δh))
        have heq1 : a + (hB + Δh) = a + hB + Δh := by ring
        have heq2 : b + (hB + Δh) = b + hB + Δh := by ring
        rw [heq1, heq2]; linarith only [hadd1, hadd2]
      have hdrop : 0 ≤ ∫ u in (b + hB)..(b + hB + Δh), chordLen R u :=
        intervalIntegral.integral_nonneg (by linarith only [hΔh_pos]) (fun u _ => chordLen_nonneg R u)
      have htop : ∫ u in (a + hB)..(a + hB + Δh), chordLen R u ≤ Δh * chordLen R Yj := by
        have hconst : ∫ _u in (a + hB)..(a + hB + Δh), chordLen R Yj = Δh * chordLen R Yj := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hconst]
        apply intervalIntegral.integral_mono_on (by linarith only [hΔh_pos]) (hcont_chord.intervalIntegrable _ _)
          intervalIntegrable_const
        intro u hu
        have ha_ge : Yj ≤ a := hYs_mono (by omega)
        exact chordLen_antitoneOn R (Set.mem_Ici.mpr hYj_nonneg)
          (Set.mem_Ici.mpr (by linarith only [hYj_nonneg, ha_ge, hu.1, hB_pos]))
          (by linarith only [ha_ge, hu.1, hB_pos])
      have hle : ∫ t in a..b, g_int t ≤ Δh * chordLen R Yj := by linarith only [hshift_eq, hdrop, htop]
      calc (18 / hB) * ∫ t in a..b, g_int t ≤ (18 / hB) * (Δh * chordLen R Yj) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (18 / hB) * Δh * chordLen R Yj := by ring
    have htail_sum :
        ∑ n ∈ Finset.Ico ncut (M : ℤ), (blockChordSumAt ωF y0 R n - blockChordSumAt ωT y0 R n) ≤
        500 * Real.sqrt R := by
      by_cases hfull : ncut = (M : ℤ)
      · subst hfull; simp
      have hncut_lt : ncut < (M : ℤ) := lt_of_le_of_ne hncut_hi hfull
      have hY_ncut_big : R - 2 * hB - Δh < Ys ncut := by
        have h1 := htail_cond hncut_lt
        rw [hYs_succ] at h1
        linarith [blockHeight_le_hB (ωF ncut)]
      have hterm_zero : ∀ n ∈ Finset.Ico ncut (M : ℤ), ncut + 5 ≤ n →
          blockChordSumAt ωF y0 R n - blockChordSumAt ωT y0 R n = 0 := by
        intro n hn hbig
        rw [hblk_diff n (by simp only [Finset.mem_Ico] at hn; omega)]
        have hYn_ge_R : R ≤ Ys n := by
          have h1 := blockBaseY_add_nat_ge ωF ncut (n - ncut).toNat
          have hc : ncut + ↑((n - ncut).toNat) = n := by omega
          rw [hc] at h1
          have h5 : (5 : ℝ) ≤ ((n - ncut).toNat : ℝ) := by exact_mod_cast (by omega : 5 ≤ (n - ncut).toNat)
          unfold Ys at hY_ncut_big ⊢; nlinarith
        have hzero_list : ∀ (l : List (Site ωF)),
            (∀ i ∈ l, R ≤ (sitePos ωF i).2 - y0) →
            (l.map (fun i => chordLen R ((sitePos ωF i).2 - y0) - chordLen R ((sitePos ωF i).2 - y0 + Δh))).sum = 0 := by
          intro l hl; induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, ih (fun x hx => hl x (List.mem_cons_of_mem a hx)), add_zero]
            have ha := hl a (List.mem_cons_self ..)
            rw [chordLen_eq_zero_of_abs_ge hR0 (by rw [abs_of_nonneg (by linarith)]; exact ha),
                chordLen_eq_zero_of_abs_ge hR0 (by rw [abs_of_nonneg (by linarith)]; linarith)]
            ring
        apply hzero_list; intro i hi
        have hib : i.blk = n := by
          unfold blockCellSites at hi
          simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi
          rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        have hy := sitePos_y_in_block ωF i; rw [hib] at hy
        unfold Ys at hYn_ge_R; linarith
      have hterm_le : ∀ n ∈ Finset.Ico ncut (M : ℤ),
          blockChordSumAt ωF y0 R n - blockChordSumAt ωT y0 R n ≤
          if n < ncut + 5 then 100 * Real.sqrt R else 0 := by
        intro n hn
        split_ifs with hlt
        · rw [hblk_diff n (by simp only [Finset.mem_Ico] at hn; omega)]
          have hYn_ge : R - 2 * hB - Δh ≤ Ys n :=
            le_trans (le_of_lt hY_ncut_big) (hYs_mono (Finset.mem_Ico.mp hn).1)
          have hpt : ∀ i ∈ blockCellSites ωF n 0,
              chordLen R ((sitePos ωF i).2 - y0) - chordLen R ((sitePos ωF i).2 - y0 + Δh) ≤ 5 * Real.sqrt R := by
            intro i hi
            have hib : i.blk = n := by
              unfold blockCellSites at hi
              simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi
              rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
            have hy := sitePos_y_in_block ωF i; rw [hib] at hy
            have hy_ge : R - 17 ≤ (sitePos ωF i).2 - y0 := by unfold Ys at hYn_ge; linarith
            have hchord_le : chordLen R ((sitePos ωF i).2 - y0) ≤ 5 * Real.sqrt R := by
              unfold chordLen
              have hsq : max (R ^ 2 - ((sitePos ωF i).2 - y0) ^ 2) 0 ≤ 36 * R := by
                apply max_le _ (by linarith); nlinarith
              have hrt : Real.sqrt (max (R ^ 2 - ((sitePos ωF i).2 - y0) ^ 2) 0) ≤ 6 * Real.sqrt R := by
                calc Real.sqrt (max (R ^ 2 - ((sitePos ωF i).2 - y0) ^ 2) 0)
                    ≤ Real.sqrt (36 * R) := Real.sqrt_le_sqrt hsq
                  _ = Real.sqrt 36 * Real.sqrt R := Real.sqrt_mul (by norm_num) R
                  _ = 6 * Real.sqrt R := by
                      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              have h2L : 2 / L ≤ 5 / 6 := by
                rw [div_le_div_iff₀ L_pos (by norm_num)]; unfold L; linarith [s7_bounds.1]
              nlinarith [Real.sqrt_nonneg R, Real.sqrt_nonneg (max (R ^ 2 - ((sitePos ωF i).2 - y0) ^ 2) 0)]
            linarith [chordLen_nonneg R ((sitePos ωF i).2 - y0 + Δh)]
          have hlen : ((blockCellSites ωF n 0).length : ℝ) ≤ 18 := by
            exact_mod_cast (by unfold blockCellSites; simp; have := blockH_le_nine (ωF n); omega :
              (blockCellSites ωF n 0).length ≤ 18)
          have h1 := hlist_sum_le (blockCellSites ωF n 0)
            (fun i => chordLen R ((sitePos ωF i).2 - y0) - chordLen R ((sitePos ωF i).2 - y0 + Δh))
            (5 * Real.sqrt R) hpt
          nlinarith [Real.sqrt_nonneg R]
        · rw [hterm_zero n hn (by omega)]
      refine le_trans (Finset.sum_le_sum hterm_le) ?_
      have hfilt : ∑ n ∈ Finset.Ico ncut (M : ℤ), (if n < ncut + 5 then 100 * Real.sqrt R else 0) =
          (((Finset.Ico ncut (M : ℤ)).filter (fun n => n < ncut + 5)).card : ℝ) * (100 * Real.sqrt R) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hfilt]
      have hcard5 : ((Finset.Ico ncut (M : ℤ)).filter (fun n => n < ncut + 5)).card ≤ 5 := by
        have hsub : (Finset.Ico ncut (M : ℤ)).filter (fun n => n < ncut + 5) ⊆ Finset.Ico ncut (ncut + 5) := by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢; omega
        calc _ ≤ (Finset.Ico ncut (ncut + 5)).card := Finset.card_le_card hsub
          _ = 5 := by rw [Int.card_Ico]; norm_num
      have hcard5r : (((Finset.Ico ncut (M : ℤ)).filter (fun n => n < ncut + 5)).card : ℝ) ≤ 5 := by
        exact_mod_cast hcard5
      nlinarith [Real.sqrt_nonneg R]
    linarith
  -- Part C: Combine Parts A and B
  have hcoeff : (1 : ℝ) / 2 ≤ 6 - (18 / hB) * Δh := by
    have hre : (18 / hB) * Δh = 54 / (7 + 2 * s2) := by
      unfold Δh; rw [hA_eq, hB_eq]
      have hden : 7 + 2 * s2 ≠ 0 := by linarith only [s2_pos]
      have hs3 := s3_ne_zero; have hs7 := s7_ne_zero
      field_simp [hden, hs3, hs7]; ring
    rw [hre]
    have hle : 54 / (7 + 2 * s2) ≤ 11 / 2 := by
      rw [div_le_div_iff₀ (by linarith only [s2_pos]) (by norm_num)]
      linarith only [s2_bounds.1]
    linarith only [hle]
  have hchord_Yj : (64 / 100 : ℝ) * R ≤ chordLen R Yj := by
    unfold chordLen
    have h1 : (3 / 4 : ℝ) * R ^ 2 ≤ R ^ 2 - Yj ^ 2 := by nlinarith only [hYj_nonneg, hYj_le]
    have h2 : (3 / 4 : ℝ) * R ^ 2 ≤ max (R ^ 2 - Yj ^ 2) 0 := le_trans h1 (le_max_left _ _)
    have hrt : (86 / 100 : ℝ) * R ≤ Real.sqrt (max (R ^ 2 - Yj ^ 2) 0) := by
      calc (86 / 100 : ℝ) * R = Real.sqrt (((86 / 100 : ℝ) * R) ^ 2) := (Real.sqrt_sq (by linarith only [hR0])).symm
        _ ≤ Real.sqrt (max (R ^ 2 - Yj ^ 2) 0) := Real.sqrt_le_sqrt (by nlinarith only [h2, sq_nonneg R])
    have h2L : (3 / 4 : ℝ) ≤ 2 / L := by
      rw [div_le_div_iff₀ (by norm_num) L_pos]; unfold L; linarith only [s7_bounds.2]
    nlinarith only [hrt, h2L, hR0, Real.sqrt_nonneg (max (R ^ 2 - Yj ^ 2) 0)]
  have hslope_j : chordLen R Yj - chordLen R (Yj + hB) ≤ 20 := by
    unfold chordLen
    have ha1 : 0 ≤ R ^ 2 - Yj ^ 2 := by nlinarith only [hYj_nonneg, hYj_le]
    have ha2 : 0 ≤ R ^ 2 - (Yj + hB) ^ 2 := by nlinarith only [hYj_nonneg, hYj_le, hhB7, hB_pos, hR]
    rw [max_eq_left ha1, max_eq_left ha2, ← mul_sub]
    have hden_ge : R ≤ Real.sqrt (R ^ 2 - Yj ^ 2) + Real.sqrt (R ^ 2 - (Yj + hB) ^ 2) := by
      have h1 : (R / 2) ^ 2 ≤ R ^ 2 - Yj ^ 2 := by nlinarith only [hYj_nonneg, hYj_le]
      have h2 : (R / 2) ^ 2 ≤ R ^ 2 - (Yj + hB) ^ 2 := by nlinarith only [hYj_nonneg, hYj_le, hhB7, hB_pos, hR]
      have s1 : R / 2 ≤ Real.sqrt (R ^ 2 - Yj ^ 2) := by
        rw [← Real.sqrt_sq (by linarith only [hR0] : 0 ≤ R / 2)]; exact Real.sqrt_le_sqrt h1
      have s2 : R / 2 ≤ Real.sqrt (R ^ 2 - (Yj + hB) ^ 2) := by
        rw [← Real.sqrt_sq (by linarith only [hR0] : 0 ≤ R / 2)]; exact Real.sqrt_le_sqrt h2
      linarith only [s1, s2]
    have hden_pos : 0 < Real.sqrt (R ^ 2 - Yj ^ 2) + Real.sqrt (R ^ 2 - (Yj + hB) ^ 2) := by
      linarith only [hden_ge, hR]
    have hrat : Real.sqrt (R ^ 2 - Yj ^ 2) - Real.sqrt (R ^ 2 - (Yj + hB) ^ 2) =
        (2 * Yj * hB + hB ^ 2) / (Real.sqrt (R ^ 2 - Yj ^ 2) + Real.sqrt (R ^ 2 - (Yj + hB) ^ 2)) := by
      rw [eq_div_iff (ne_of_gt hden_pos)]
      have s1 := Real.sq_sqrt ha1; have s2 := Real.sq_sqrt ha2; nlinarith only [s1, s2]
    rw [hrat]
    have hnum_le : 2 * Yj * hB + hB ^ 2 ≤ 10 * R := by nlinarith only [hYj_nonneg, hYj_le, hhB7, hB_pos, hR]
    have hdiv_le : (2 * Yj * hB + hB ^ 2) / (Real.sqrt (R ^ 2 - Yj ^ 2) + Real.sqrt (R ^ 2 - (Yj + hB) ^ 2)) ≤ 10 := by
      rw [div_le_iff₀ hden_pos]; nlinarith only [hnum_le, hden_ge]
    have h2L_le1 : 2 / L ≤ 1 := by rw [div_le_one L_pos]; linarith only [hL2]
    have hrat_nn : 0 ≤ (2 * Yj * hB + hB ^ 2) / (Real.sqrt (R ^ 2 - Yj ^ 2) + Real.sqrt (R ^ 2 - (Yj + hB) ^ 2)) :=
      div_nonneg (by nlinarith only [hYj_nonneg, hB_pos]) (le_of_lt hden_pos)
    nlinarith only [hdiv_le, h2L_le1, hrat_nn]
  have hsqrt_le : Real.sqrt R ≤ R / 10000 := by
    have h1 : R ≤ (R / 10000) ^ 2 := by nlinarith only [hR]
    calc Real.sqrt R ≤ Real.sqrt ((R / 10000) ^ 2) := Real.sqrt_le_sqrt h1
      _ = R / 10000 := Real.sqrt_sq (by linarith only [hR0])
  have hmain_comb : (1 : ℝ) / 2 * chordLen R Yj ≤ (6 - (18 / hB) * Δh) * chordLen R Yj :=
    mul_le_mul_of_nonneg_right hcoeff (chordLen_nonneg R Yj)
  have hprod_ge : (32 / 100 : ℝ) * R ≤ (1 : ℝ) / 2 * chordLen R Yj := by linarith only [hchord_Yj]
  have hrew_diff : 6 * chordLen R Yj - (18 / hB) * Δh * chordLen R Yj =
      (6 - (18 / hB) * Δh) * chordLen R Yj := by ring
  linarith only [hblk_j, hshift_upper, hslope_j, hsqrt_le, hmain_comb, hprod_ge, hrew_diff, hR]

/-- Finite-window dependence: `horizAvgBallCountAt ω y₀ R` depends only on the finite block
window `Finset.Icc (-M) M` for `M = statWindowBlocks R`. -/
lemma horizAvgBallCountAt_eq_of_eqOn_Icc (R y0 : ℝ) (hR : 0 ≤ R) (hy0_lo : 0 ≤ y0) (hy0_hi : y0 ≤ hB)
    (ω₁ ω₂ : ℤ → Bool) (heq : ∀ n ∈ Finset.Icc (-(statWindowBlocks R : ℤ)) (statWindowBlocks R : ℤ), ω₁ n = ω₂ n) :
    horizAvgBallCountAt ω₁ y0 R = horizAvgBallCountAt ω₂ y0 R := by
  set M := statWindowBlocks R
  rw [horizAvgBallCountAt_eq_sum_chords ω₁ y0 R hR hy0_lo hy0_hi M le_rfl,
      horizAvgBallCountAt_eq_sum_chords ω₂ y0 R hR hy0_lo hy0_hi M le_rfl]
  have hY : ∀ n : ℤ, -(M : ℤ) ≤ n → n ≤ (M : ℤ) → blockBaseY ω₁ n = blockBaseY ω₂ n := by
    intro n hlo hhi
    cases n with
    | ofNat k =>
      have hk : k ≤ M := Int.ofNat_le.mp hhi
      clear hlo hhi
      induction k with
      | zero => change blockBaseY ω₁ 0 = blockBaseY ω₂ 0; rw [blockBaseY_zero, blockBaseY_zero]
      | succ k ih =>
        have hc : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
        have hk_eq : ω₁ (Int.ofNat k) = ω₂ (Int.ofNat k) := heq (k : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [hc, blockBaseY_succ, blockBaseY_succ, ih (by omega), hk_eq]
    | negSucc k =>
      have hk : k + 1 ≤ M := by omega
      clear hlo hhi
      induction k with
      | zero =>
        have h1 : Int.negSucc 0 = (0 : ℤ) - 1 := rfl
        have hm1 : ω₁ ((0 : ℤ) - 1) = ω₂ ((0 : ℤ) - 1) := by
          simpa using heq (-1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [h1, blockBaseY_pred, blockBaseY_pred, blockBaseY_zero, blockBaseY_zero, hm1]
      | succ k ih =>
        have h1 : Int.negSucc (k + 1) = Int.negSucc k - 1 := by omega
        rw [h1, blockBaseY_pred, blockBaseY_pred, ih (by omega),
            heq (Int.negSucc k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  apply Finset.sum_congr rfl; intro n hn
  simp only [Finset.mem_Ico] at hn
  have hωn := heq n (Finset.mem_Icc.mpr ⟨hn.1, le_of_lt hn.2⟩)
  have hYn : blockBaseY ω₁ n = blockBaseY ω₂ n + 0 := by rw [add_zero]; exact hY n hn.1 (le_of_lt hn.2)
  rw [blockChordSumAt_eq_shift ω₁ ω₂ y0 R 0 n hωn hYn]; simp only [add_zero]; rfl

/-- Pointwise Law of Total Variance over horizontal phase `x₀ ∈ [0, L)` at arbitrary height `y₀`. -/
lemma horiz_ltv_at (ω : ℤ → Bool) (y0 R μ : ℝ) (hR : 0 ≤ R) (hy0_lo : 0 ≤ y0) (hy0_hi : y0 ≤ hB) :
    L * (horizAvgBallCountAt ω y0 R - μ) ^ 2 ≤
    ∫ x0 in Set.Ico (0 : ℝ) L, ((ballCount (Sigma7Packing ω) (x0, y0) R : ℝ) - μ) ^ 2 := by
  set f : ℝ → ℝ := fun x0 => (ballCount (Sigma7Packing ω) (x0, y0) R : ℝ)
  set g : ℝ := horizAvgBallCountAt ω y0 R
  have hfin_Ico : volume (Set.Ico (0 : ℝ) L) < ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hf_meas : Measurable f := by
    have : f = (fun z => (ballCount (statPacking z) (0, 0) R : ℝ)) ∘ (fun x0 => (ω, x0, y0)) := by
      ext x0; exact (congrArg Nat.cast (ballCount_statPacking_eq ω x0 y0 R)).symm
    rw [this]
    exact (measurable_statBallCount_zero R).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  set M := statWindowBlocks R
  set Mh : ℕ := Nat.ceil ((R + L + 20) / L) + 4
  set C : ℝ := ((2 * M : ℕ) : ℝ) * 18 * ((2 * Mh : ℕ) : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have hf_bnd : ∀ x0 ∈ Set.Ico (0 : ℝ) L, ‖f x0‖ ≤ C := by
    intro x0 hx0
    have hnn : 0 ≤ f x0 := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have htri := ballCount_eq_triple_sum_at ω y0 R hR hy0_lo hy0_hi M le_rfl x0 hx0
    change (ballCount (Sigma7Packing ω) (x0, y0) R : ℝ) ≤ C
    rw [htri]
    have h1 : ∀ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
        ∑ i ∈ (blockCellSites ω n 0).toFinset,
          ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
            (if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2 then (1 : ℝ) else 0) ≤
        18 * ((2 * Mh : ℕ) : ℝ) := by
      intro n _
      have hinner : ∀ i ∈ (blockCellSites ω n 0).toFinset,
          ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
            (if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, y0) ≤ R ^ 2 then (1 : ℝ) else 0) ≤
          ((2 * Mh : ℕ) : ℝ) := by
        intro i _
        calc _ ≤ ∑ _m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ), (1 : ℝ) :=
              Finset.sum_le_sum (fun m _ => by split_ifs <;> norm_num)
          _ = ((Finset.Ico (-(Mh : ℤ)) (Mh : ℤ)).card : ℝ) := by simp
          _ = ((2 * Mh : ℕ) : ℝ) := by rw [Int.card_Ico]; exact_mod_cast (by omega : ((Mh : ℤ) - -(Mh : ℤ)).toNat = 2 * Mh)
      calc _ ≤ ∑ _i ∈ (blockCellSites ω n 0).toFinset, ((2 * Mh : ℕ) : ℝ) := Finset.sum_le_sum hinner
        _ = (((blockCellSites ω n 0).toFinset.card : ℕ) : ℝ) * ((2 * Mh : ℕ) : ℝ) := by simp
        _ ≤ 18 * ((2 * Mh : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hc1 : (blockCellSites ω n 0).toFinset.card ≤ (blockCellSites ω n 0).length := List.toFinset_card_le _
            have hc2 : (blockCellSites ω n 0).length ≤ 18 := by
              unfold blockCellSites; simp; have := blockH_le_nine (ω n); omega
            exact_mod_cast le_trans hc1 hc2
    calc _ ≤ ∑ _n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), (18 * ((2 * Mh : ℕ) : ℝ)) := Finset.sum_le_sum h1
      _ = ((Finset.Ico (-(M : ℤ)) (M : ℤ)).card : ℝ) * (18 * ((2 * Mh : ℕ) : ℝ)) := by simp
      _ = C := by
          have hcard : ((Finset.Ico (-(M : ℤ)) (M : ℤ)).card : ℝ) = ((2 * M : ℕ) : ℝ) := by
            rw [Int.card_Ico]; exact_mod_cast (by omega : ((M : ℤ) - -(M : ℤ)).toNat = 2 * M)
          rw [hcard]; unfold C; ring
  have hf_int : IntegrableOn f (Set.Ico (0 : ℝ) L) volume := by
    refine IntegrableOn.of_bound hfin_Ico hf_meas.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x0 hx0
    exact hf_bnd x0 hx0
  have hsq_int : IntegrableOn (fun x0 => (f x0 - μ) ^ 2) (Set.Ico (0 : ℝ) L) volume := by
    refine IntegrableOn.of_bound hfin_Ico ((hf_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((C + |μ|) ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x0 hx0
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb := hf_bnd x0 hx0; rw [Real.norm_eq_abs] at hb
    have habs : |f x0 - μ| ≤ C + |μ| := le_trans (abs_sub (f x0) μ) (by linarith only [hb])
    have h1 := (abs_le.mp habs).1
    have h2 := (abs_le.mp habs).2
    nlinarith only [h1, h2]
  have hlin1_int : IntegrableOn (fun x0 => 2 * (g - μ) * (f x0 - g)) (Set.Ico (0 : ℝ) L) volume :=
    (hf_int.sub (integrableOn_const hfin_Ico.ne)).const_mul (2 * (g - μ))
  have hlin_int : IntegrableOn (fun x0 => 2 * (g - μ) * (f x0 - g) + (g - μ) ^ 2) (Set.Ico (0 : ℝ) L) volume :=
    hlin1_int.add (integrableOn_const hfin_Ico.ne)
  have hpt : ∀ x0 : ℝ, 2 * (g - μ) * (f x0 - g) + (g - μ) ^ 2 ≤ (f x0 - μ) ^ 2 := by
    intro x0; nlinarith [sq_nonneg (f x0 - g)]
  have hint_le : ∫ x0 in Set.Ico (0 : ℝ) L, (2 * (g - μ) * (f x0 - g) + (g - μ) ^ 2) ≤
      ∫ x0 in Set.Ico (0 : ℝ) L, (f x0 - μ) ^ 2 :=
    setIntegral_mono_on hlin_int hsq_int measurableSet_Ico (fun x0 _ => hpt x0)
  have heval : ∫ x0 in Set.Ico (0 : ℝ) L, (2 * (g - μ) * (f x0 - g) + (g - μ) ^ 2) = L * (g - μ) ^ 2 := by
    rw [integral_add hlin1_int (integrableOn_const hfin_Ico.ne),
        integral_const_mul, integral_sub hf_int (integrableOn_const hfin_Ico.ne),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
        measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (le_of_lt L_pos)]
    have hg_int : ∫ x0 in Set.Ico (0 : ℝ) L, f x0 = L * g := by
      unfold g horizAvgBallCountAt f
      field_simp [L_ne_zero]
    rw [hg_int]; ring
  linarith only [hint_le, heval]

/-- Integration against the finite product measure `Measure.pi (fun _ : W => bernHalf)` is
the uniform finite average over `W → Bool`. -/
lemma integral_measure_pi_bernHalf (W : Finset ℤ) (f : (W → Bool) → ℝ) :
    ∫ ξ, f ξ ∂(Measure.pi (fun _ : W => bernHalf)) = (∑ ξ : W → Bool, f ξ) / (2 ^ W.card : ℝ) := by
  have : ∀ _ : W, IsFiniteMeasure bernHalf := fun _ => inferInstance
  rw [integral_fintype Integrable.of_finite]
  have hsing : ∀ ξ : W → Bool,
      ((Measure.pi (fun _ : W => bernHalf)) {ξ}).toReal = (1 / 2 : ℝ) ^ W.card := by
    intro ξ
    rw [Measure.pi_singleton]
    have hprod : (∏ i : W, bernHalf {ξ i}) = ∏ _i : W, ((1 / 2 : ℝ≥0∞)) := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      cases ξ i
      · exact bernHalf_singleton_false
      · exact bernHalf_singleton_true
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ENNReal.toReal_pow]
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
  simp_rw [measureReal_def, hsing, smul_eq_mul]
  rw [← Finset.mul_sum, one_div_pow, one_div_mul_eq_div]

/-- Elementary `L²` optimality of the sample mean on any nonempty finite type. -/
lemma finset_sq_sub_mean_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (μ : ℝ) :
    let m := (∑ x : α, f x) / (Fintype.card α : ℝ)
    ∑ x : α, (f x - m) ^ 2 ≤ ∑ x : α, (f x - μ) ^ 2 := by
  dsimp only
  set N : ℝ := (Fintype.card α : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  set m : ℝ := (∑ x : α, f x) / N
  have hsum_m : ∑ x : α, (f x - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold m; field_simp [hN_ne]; ring
  have hdiff : ∑ x : α, (f x - μ) ^ 2 - ∑ x : α, (f x - m) ^ 2 = N * (m - μ) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ x : α, (f x - μ) ^ 2 - (f x - m) ^ 2 = 2 * (m - μ) * (f x - m) + (m - μ) ^ 2 := by
      intro x; ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_m, mul_zero, zero_add,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnn : 0 ≤ N * (m - μ) ^ 2 := mul_nonneg (le_of_lt hN_pos) (sq_nonneg _)
  linarith only [hdiff, hnn]

/-- Zero-extension of a finite block-window assignment `ξ : W → Bool` to `ℤ → Bool`. -/
def extendWindow (W : Finset ℤ) (ξ : W → Bool) : ℤ → Bool :=
  fun n => if h : n ∈ W then ξ ⟨n, h⟩ else false

/-- Pointwise-in-`y₀` cubic variance lower bound over the finite window `W = Icc (-M') M'`
conditioned on `ω 0 = b`, valid uniformly for **every** candidate mean `μ : ℝ`. -/
lemma window_conditioned_var_ge (R : ℝ) (hR : 100000000 ≤ R) (μ : ℝ) (b : Bool)
    (y0 : ℝ) (hy0_lo : 0 ≤ y0) (hy0_hi : y0 < blockHeight b) :
    let M' := statWindowBlocks R
    let W := Finset.Icc (-(M' : ℤ)) (M' : ℤ)
    let m : ℕ := Nat.floor (R / (2 * hB))
    have h0W : (0 : ℤ) ∈ W := by simp [W]
    (1 / 2 : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4) ≤
    (∑ ξ : W → Bool,
      if ξ ⟨0, h0W⟩ = b then (horizAvgBallCountAt (extendWindow W ξ) y0 R - μ) ^ 2 else 0) /
      (2 ^ W.card : ℝ) := by
  dsimp only
  set M' := statWindowBlocks R
  set W := Finset.Icc (-(M' : ℤ)) (M' : ℤ)
  set m : ℕ := Nat.floor (R / (2 * hB))
  have h0W : (0 : ℤ) ∈ W := by simp [W]
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hhB7 : hB < 7 := stat_hB_lt_seven
  have hm_r : (m : ℝ) ≤ R / (2 * hB) := Nat.floor_le (div_nonneg hR0 (by linarith only [hB_pos]))
  have hm_le_M' : m ≤ M' := by
    have h1 : R / (2 * hB) ≤ (R + hB) / hA := by
      rw [div_le_div_iff₀ (by linarith only [hB_pos]) hA_pos]
      nlinarith only [hA_lt_hB, hB_pos, hR0]
    have h2 : (R + hB) / hA ≤ (Nat.ceil ((R + hB) / hA) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((R + hB) / hA) : ℝ) + 4 = (M' : ℝ) := by unfold M' statWindowBlocks; push_cast; ring
    have h4 : (m : ℝ) ≤ (M' : ℝ) := by linarith only [hm_r, h1, h2, h3]
    exact_mod_cast h4
  set W₀ : Finset ℤ := Finset.Icc (1 : ℤ) (m : ℤ)
  set W₁ : Finset ℤ := W \ W₀
  have hW₀_sub : W₀ ⊆ W := by
    intro n hn; simp only [W₀, W, Finset.mem_Icc] at hn ⊢; omega
  have h0W₁ : (0 : ℤ) ∈ W₁ := by
    simp only [W₁, W₀, W, Finset.mem_sdiff, Finset.mem_Icc]; omega
  have hcard_W₀ : W₀.card = m := by
    rw [Int.card_Icc]; omega
  have hcard_split : W.card = m + W₁.card := by
    have h1 : W₀.card + W₁.card = W.card := Finset.card_sdiff_add_card_eq_card hW₀_sub ▸ add_comm _ _
    omega
  -- Equivalence `(Fin m → Bool) × (W₁ → Bool) ≃ (W → Bool)`
  let toW : (Fin m → Bool) × (W₁ → Bool) → (W → Bool) := fun ⟨α, η⟩ ⟨n, hn⟩ =>
    if h : (1 : ℤ) ≤ n ∧ n ≤ (m : ℤ) then
      α ⟨(n - 1).toNat, by omega⟩
    else
      η ⟨n, Finset.mem_sdiff.mpr ⟨hn, by simp only [W₀, Finset.mem_Icc]; exact h⟩⟩
  let fromW : (W → Bool) → (Fin m → Bool) × (W₁ → Bool) := fun ξ =>
    (fun j : Fin m => ξ ⟨(j.val : ℤ) + 1, by simp only [W, Finset.mem_Icc]; omega⟩,
     fun x : W₁ => ξ ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩)
  let e : (Fin m → Bool) × (W₁ → Bool) ≃ (W → Bool) :=
    { toFun := toW
      invFun := fromW
      left_inv := by
        rintro ⟨α, η⟩
        ext j
        · simp only [fromW, toW]
          have hcond : (1 : ℤ) ≤ (j.val : ℤ) + 1 ∧ (j.val : ℤ) + 1 ≤ (m : ℤ) := by omega
          rw [dite_eq_left hcond]
          congr 1; apply Fin.ext; dsimp; omega
        · simp only [fromW, toW]
          have hnot : ¬((1 : ℤ) ≤ j.val ∧ j.val ≤ (m : ℤ)) := by
            have := (Finset.mem_sdiff.mp j.property).2
            simp only [W₀, Finset.mem_Icc] at this; exact this
          simp only [hnot, ↓reduceDIte]
      right_inv := by
        intro ξ
        ext ⟨n, hn⟩
        simp only [toW, fromW]
        split_ifs with h
        · congr 1; apply Subtype.ext; dsimp; omega
        · rfl }
  -- Reindex the sum over `W → Bool` via `e`
  have hsum_eq :
      ∑ ξ : W → Bool,
        (if ξ ⟨0, h0W⟩ = b then (horizAvgBallCountAt (extendWindow W ξ) y0 R - μ) ^ 2 else 0) =
      ∑ η : W₁ → Bool,
        if η ⟨0, h0W₁⟩ = b then
          ∑ α : Fin m → Bool, (horizAvgBallCountAt (extendWindow W (e (α, η))) y0 R - μ) ^ 2
        else 0 := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl; intro η _
    have h0_eq : ∀ α : Fin m → Bool, (e (α, η)) ⟨0, h0W⟩ = η ⟨0, h0W₁⟩ := fun α => by
      simp only [e, Equiv.coe_fn_mk, toW]
      have hnot : ¬((1 : ℤ) ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (m : ℤ)) := by omega
      simp only [hnot, ↓reduceDIte]
    simp_rw [h0_eq]
    by_cases hη : η ⟨0, h0W₁⟩ = b
    · simp only [hη, ↓reduceIte]
    · simp only [hη, ↓reduceIte, Finset.sum_const_zero]
  rw [hsum_eq]
  -- For each `η` with `η ⟨0, h0W₁⟩ = b`, lower bound the inner `Fin m → Bool` sum via `boolCube_var_ge`!
  have hinner_ge : ∀ η : W₁ → Bool, η ⟨0, h0W₁⟩ = b →
      (2 ^ m : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4) ≤
      ∑ α : Fin m → Bool, (horizAvgBallCountAt (extendWindow W (e (α, η))) y0 R - μ) ^ 2 := by
    intro η hη
    let gη : (Fin m → Bool) → ℝ := fun α => horizAvgBallCountAt (extendWindow W (e (α, η))) y0 R
    have hflip : ∀ (j : Fin m), j.val < m → ∀ (α : Fin m → Bool),
        R / 4 ≤ gη (Function.update α j true) - gη (Function.update α j false) := by
      intro j _ α
      set ω := extendWindow W (e (α, η))
      have hupd : ∀ b' : Bool,
          extendWindow W (e (Function.update α j b', η)) = Function.update ω ((j.val : ℤ) + 1) b' := by
        intro b'
        ext n
        by_cases hnj : n = (j.val : ℤ) + 1
        · subst hnj
          have hnW : ((j.val : ℤ) + 1) ∈ W := by simp only [W, Finset.mem_Icc]; omega
          have hcond : (1 : ℤ) ≤ (j.val : ℤ) + 1 ∧ (j.val : ℤ) + 1 ≤ (m : ℤ) := by omega
          dsimp only [extendWindow, e, Equiv.coe_fn_mk, toW]
          rw [dite_eq_left hnW, dite_eq_left hcond, Function.update_self]
          have hj_eq : (⟨(((j.val : ℤ) + 1 - 1).toNat), by omega⟩ : Fin m) = j := by apply Fin.ext; dsimp; omega
          rw [hj_eq, Function.update_self]
        · rw [Function.update_of_ne hnj]
          dsimp only [ω, extendWindow, e, Equiv.coe_fn_mk, toW]
          by_cases hnW : n ∈ W
          · rw [dite_eq_left hnW, dite_eq_left hnW]
            by_cases hcond : (1 : ℤ) ≤ n ∧ n ≤ (m : ℤ)
            · rw [dite_eq_left hcond, dite_eq_left hcond]
              have hne_j : (⟨(n - 1).toNat, by omega⟩ : Fin m) ≠ j := by
                intro heq
                have := congrArg Fin.val heq; dsimp at this; omega
              rw [Function.update_of_ne hne_j]
            · rw [dite_eq_right hcond, dite_eq_right hcond]
          · rw [dite_eq_right hnW, dite_eq_right hnW]
      have hω0 : ω 0 = b := by
        unfold ω extendWindow
        simp only [h0W, ↓reduceDIte, e, Equiv.coe_fn_mk, toW]
        have hnot : ¬((1 : ℤ) ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (m : ℤ)) := by omega
        simp only [hnot, ↓reduceDIte]; exact hη
      have hj_hB : ((j.val + 1 : ℕ) : ℝ) * hB ≤ R / 2 := by
        have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : j.val + 1 ≤ m)
        have h1 : ((j.val + 1 : ℕ) : ℝ) ≤ R / (2 * hB) := le_trans hj_le hm_r
        have h2 := (le_div_iff₀ (by linarith only [hB_pos] : 0 < 2 * hB)).mp h1
        linarith only [h2]
      have hcastZ : ((j.val + 1 : ℕ) : ℤ) = (j.val : ℤ) + 1 := by push_cast; ring
      dsimp only [gη]
      rw [hupd true, hupd false, ← hcastZ]
      exact horizAvgBallCountAt_flip_ge R hR ω y0 hy0_lo (by rwa [hω0]) (j.val + 1) (by omega) hj_hB
    have hcube := boolCube_var_ge m m le_rfl gη (R / 4) (by linarith only [hR0]) hflip
    dsimp only at hcube
    have hopt := finset_sq_sub_mean_le gη μ
    dsimp only at hopt
    have hcard_f : (Fintype.card (Fin m → Bool) : ℝ) = (2 ^ m : ℝ) := by
      simp [Fintype.card_pi]
    rw [hcard_f] at hopt
    have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hcube' := (le_div_iff₀ h2pos).mp hcube
    calc (2 ^ m : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4)
        = ((m : ℝ) * (R / 4) ^ 2 / 4) * (2 ^ m : ℝ) := by ring
      _ ≤ ∑ α : Fin m → Bool, (gη α - (∑ x : Fin m → Bool, gη x) / (2 ^ m : ℝ)) ^ 2 := hcube'
      _ ≤ ∑ α : Fin m → Bool, (gη α - μ) ^ 2 := hopt
  -- Count `η : W₁ → Bool` with `η ⟨0, h0W₁⟩ = b`: exact half of `2 ^ W₁.card`!
  have hcount_half :
      ∑ η : W₁ → Bool, (if η ⟨0, h0W₁⟩ = b then (1 : ℝ) else 0) = (2 ^ W₁.card : ℝ) / 2 := by
    let flip0 : (W₁ → Bool) ≃ (W₁ → Bool) :=
      { toFun := fun η => Function.update η ⟨0, h0W₁⟩ (!η ⟨0, h0W₁⟩)
        invFun := fun η => Function.update η ⟨0, h0W₁⟩ (!η ⟨0, h0W₁⟩)
        left_inv := fun η => by
          ext x; by_cases hx : x = ⟨0, h0W₁⟩
          · subst hx; simp
          · simp [Function.update_of_ne hx]
        right_inv := fun η => by
          ext x; by_cases hx : x = ⟨0, h0W₁⟩
          · subst hx; simp
          · simp [Function.update_of_ne hx] }
    have hsame : ∑ η : W₁ → Bool, (if η ⟨0, h0W₁⟩ = b then (1 : ℝ) else 0) =
        ∑ η : W₁ → Bool, (if η ⟨0, h0W₁⟩ = !b then (1 : ℝ) else 0) := by
      rw [← Equiv.sum_comp flip0]
      apply Finset.sum_congr rfl; intro η _
      simp only [flip0, Equiv.coe_fn_mk, Function.update_self]
      cases η ⟨0, h0W₁⟩ <;> cases b <;> rfl
    have htot :
        (∑ η : W₁ → Bool, (if η ⟨0, h0W₁⟩ = b then (1 : ℝ) else 0)) +
        (∑ η : W₁ → Bool, (if η ⟨0, h0W₁⟩ = !b then (1 : ℝ) else 0)) = (2 ^ W₁.card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ η : W₁ → Bool,
          (if η ⟨0, h0W₁⟩ = b then (1 : ℝ) else 0) + (if η ⟨0, h0W₁⟩ = !b then (1 : ℝ) else 0) = 1 := by
        intro η; cases η ⟨0, h0W₁⟩ <;> cases b <;> norm_num
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ]
      simp [Fintype.card_pi]
    linarith only [hsame, htot]
  have hsum_ge :
      ((2 ^ W₁.card : ℝ) / 2) * ((2 ^ m : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4)) ≤
      ∑ η : W₁ → Bool,
        if η ⟨0, h0W₁⟩ = b then
          ∑ α : Fin m → Bool, (horizAvgBallCountAt (extendWindow W (e (α, η))) y0 R - μ) ^ 2
        else 0 := by
    calc ((2 ^ W₁.card : ℝ) / 2) * ((2 ^ m : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4))
        = (∑ η : W₁ → Bool, (if η ⟨0, h0W₁⟩ = b then (1 : ℝ) else 0)) *
            ((2 ^ m : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4)) := by rw [hcount_half]
      _ = ∑ η : W₁ → Bool,
            if η ⟨0, h0W₁⟩ = b then (2 ^ m : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4) else 0 := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro η _; split_ifs <;> ring
      _ ≤ ∑ η : W₁ → Bool,
            if η ⟨0, h0W₁⟩ = b then
              ∑ α : Fin m → Bool, (horizAvgBallCountAt (extendWindow W (e (α, η))) y0 R - μ) ^ 2
            else 0 := by
          apply Finset.sum_le_sum; intro η _
          split_ifs with hη
          · exact hinner_ge η hη
          · exact le_rfl
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ W.card : ℝ))]
  have hpow : (2 ^ W.card : ℝ) = (2 ^ m : ℝ) * (2 ^ W₁.card : ℝ) := by
    rw [hcard_split, pow_add]
  rw [hpow]
  linarith only [hsum_ge]

set_option maxHeartbeats 800000 in
/-- **Main Stationary Bernoulli Cubic Variance Lower Bound**:
For every radius `R ≥ 10⁸` and **every** real number `μ : ℝ` (in particular the exact mean
`μ = rhoBarRun * π * R²`), the stationary number variance satisfies
`∫ z, (N_Φ(B(0, R)) - μ)² dP ≥ (1 / 1000) * R³`. -/
theorem stationary_bernoulli_var_ge_cubic (R : ℝ) (hR : 100000000 ≤ R) (μ : ℝ) :
    (1 : ℝ) / 1000 * R ^ 3 ≤
    ∫ z, ((ballCount (statPacking z) (0, 0) R : ℝ) - μ) ^ 2 ∂statMeasure := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hhB7 : hB < 7 := stat_hB_lt_seven
  set M' := statWindowBlocks R
  set W := Finset.Icc (-(M' : ℤ)) (M' : ℤ)
  have h0W : (0 : ℤ) ∈ W := by simp [W]
  set m : ℕ := Nat.floor (R / (2 * hB))
  set F : StatSample → ℝ := fun z => ((ballCount (statPacking z) (0, 0) R : ℝ) - μ) ^ 2
  obtain ⟨C, hC0, hCbnd⟩ := ballCount_statPacking_bound R hR0
  have hF_meas : Measurable F := ((measurable_statBallCount_zero R).sub measurable_const).pow_const 2
  have hF_int_dom : IntegrableOn F statDomain statAmbientMeasure := by
    refine IntegrableOn.of_bound (by rw [statAmbientMeasure_statDomain]; exact ENNReal.ofReal_lt_top)
      hF_meas.aestronglyMeasurable ((C + |μ|) ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_statDomain] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb := hCbnd z hz
    have hnn : 0 ≤ (ballCount (statPacking z) (0, 0) R : ℝ) := Nat.cast_nonneg _
    have habs : |(ballCount (statPacking z) (0, 0) R : ℝ) - μ| ≤ C + |μ| :=
      le_trans (abs_sub _ _) (by rw [abs_of_nonneg hnn]; linarith only [hb])
    have h1 := (abs_le.mp habs).1
    have h2 := (abs_le.mp habs).2
    nlinarith only [h1, h2]
  -- Lower bound each branch `S_b = {ω | ω 0 = b} ×ˢ (Ico 0 L ×ˢ Ico 0 (blockHeight b))`
  have hbranch_ge : ∀ b : Bool,
      L * blockHeight b * ((1 / 2 : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4)) ≤
      ∫ z in ({ω : ℤ → Bool | ω 0 = b} ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) (blockHeight b))),
        F z ∂statAmbientMeasure := by
    intro b
    set Ab : Set (ℤ → Bool) := {ω | ω 0 = b}
    set Ib : Set ℝ := Set.Ico (0 : ℝ) (blockHeight b)
    set Sb : Set StatSample := Ab ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Ib)
    have hAb_meas : MeasurableSet Ab := measurableSet_eval_zero b
    have hSb_sub : Sb ⊆ statDomain := by
      rintro ⟨ω, x0, y0⟩ ⟨hω, hx, hy⟩
      have hω' : ω 0 = b := hω
      refine ⟨hx.1, hx.2, hy.1, ?_⟩
      dsimp only; rw [hω']; exact hy.2
    have hF_int_Sb : IntegrableOn F Sb statAmbientMeasure := hF_int_dom.mono_set hSb_sub
    unfold statAmbientMeasure at hF_int_Sb ⊢
    rw [MeasureTheory.setIntegral_prod _ hF_int_Sb]
    -- Define the finite chord-sum function `chordSum ω y0` (continuous in `y0`, agrees with `horizAvgBallCountAt` on `Ib`)
    let chordSum : (ℤ → Bool) → ℝ → ℝ := fun ω y0 =>
      ∑ n ∈ Finset.Ico (-(M' : ℤ)) (M' : ℤ), blockChordSumAt ω y0 R n
    have hfinset_cont : ∀ {ι : Type} (s : Finset ι) (g : ι → ℝ → ℝ),
        (∀ i ∈ s, Continuous (g i)) → Continuous (fun y : ℝ => ∑ i ∈ s, g i y) := by
      classical
      intro ι s g hg
      induction s using Finset.induction_on with
      | empty => simp; exact continuous_const
      | @insert a t ha ih =>
        have hfun : (fun y : ℝ => ∑ i ∈ insert a t, g i y) = fun y => g a y + ∑ i ∈ t, g i y := by
          ext y; exact Finset.sum_insert ha
        rw [hfun]
        exact (hg a (Finset.mem_insert_self a t)).add (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))
    have hchordSum_cont : ∀ ω : ℤ → Bool, Continuous (chordSum ω) := by
      intro ω
      change Continuous (fun y0 : ℝ => ∑ n ∈ Finset.Ico (-(M' : ℤ)) (M' : ℤ), blockChordSumAt ω y0 R n)
      refine hfinset_cont _ _ (fun n _ => ?_)
      unfold blockChordSumAt
      have hlist : ∀ l : List (Site ω), Continuous (fun y0 : ℝ => (l.map (fun i => chordLen R ((sitePos ω i).2 - y0))).sum) := by
        intro l; induction l with
        | nil => simp; exact continuous_const
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          have ha : Continuous (fun y0 : ℝ => chordLen R ((sitePos ω a).2 - y0)) := by
            unfold chordLen
            exact continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.sub ((continuous_const.sub continuous_id).pow 2)).max continuous_const))
          exact ha.add ih
      exact hlist _
    have hchordSum_eq : ∀ ω : ℤ → Bool, ∀ y0 ∈ Ib, horizAvgBallCountAt ω y0 R = chordSum ω y0 := fun ω y0 hy0 =>
      horizAvgBallCountAt_eq_sum_chords ω y0 R hR0 hy0.1 (le_trans (le_of_lt hy0.2) (blockHeight_le_hB b)) M' le_rfl
    have hchordSum_int : ∀ ω : ℤ → Bool, IntegrableOn (fun y0 : ℝ => L * (chordSum ω y0 - μ) ^ 2) Ib volume := by
      intro ω
      have hc : Continuous (fun y0 : ℝ => L * (chordSum ω y0 - μ) ^ 2) :=
        continuous_const.mul (((hchordSum_cont ω).sub continuous_const).pow 2)
      exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    -- Step 1: For each `ω ∈ Ab`, apply Fubini on `(x0, y0)` and `horiz_ltv_at` pointwise!
    have hω_le : ∀ ω ∈ Ab,
        ∫ y0 in Ib, L * (chordSum ω y0 - μ) ^ 2 ≤
        ∫ p in (Set.Ico (0 : ℝ) L ×ˢ Ib), F (ω, p) ∂(volume.prod volume) := by
      intro ω hω
      have hω' : ω 0 = b := hω
      have hF_int_xy : IntegrableOn (fun p : ℝ × ℝ => F (ω, p)) (Set.Ico (0 : ℝ) L ×ˢ Ib) (volume.prod volume) := by
        refine IntegrableOn.of_bound
          (by rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          (hF_meas.comp measurable_prodMk_left).aestronglyMeasurable ((C + |μ|) ^ 2) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with ⟨x0, y0⟩ ⟨hx, hy⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hz : (ω, x0, y0) ∈ statDomain := ⟨hx.1, hx.2, hy.1, by dsimp only; rw [hω']; exact hy.2⟩
        have hb := hCbnd (ω, x0, y0) hz
        have hnn : 0 ≤ (ballCount (statPacking (ω, x0, y0)) (0, 0) R : ℝ) := Nat.cast_nonneg _
        have habs : |(ballCount (statPacking (ω, x0, y0)) (0, 0) R : ℝ) - μ| ≤ C + |μ| :=
          le_trans (abs_sub _ _) (by rw [abs_of_nonneg hnn]; linarith only [hb])
        have h1 := (abs_le.mp habs).1
        have h2 := (abs_le.mp habs).2
        nlinarith only [h1, h2]
      have hF_int_xy' : Integrable (fun p : ℝ × ℝ => F (ω, p))
          ((volume.restrict (Set.Ico (0 : ℝ) L)).prod (volume.restrict Ib)) := by
        rwa [Measure.prod_restrict]
      rw [← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hF_int_xy']
      have hrhs_int : IntegrableOn (fun y0 : ℝ => ∫ x0 in Set.Ico (0 : ℝ) L, F (ω, x0, y0)) Ib volume :=
        hF_int_xy'.integral_prod_right
      apply setIntegral_mono_on (hchordSum_int ω) hrhs_int measurableSet_Ico
      intro y0 hy0
      rw [← hchordSum_eq ω y0 hy0]
      have hltv := horiz_ltv_at ω y0 R μ hR0 hy0.1 (le_trans (le_of_lt hy0.2) (blockHeight_le_hB b))
      have hcongr : (fun x0 : ℝ => F (ω, x0, y0)) =
          (fun x0 : ℝ => ((ballCount (Sigma7Packing ω) (x0, y0) R : ℝ) - μ) ^ 2) := by
        ext x0; unfold F; rw [ballCount_statPacking_eq]
      rw [hcongr]; exact hltv
    -- Step 2: Integrate `hω_le` over `ω ∈ Ab` and reduce via `integral_restrict_infinitePi` to `W → Bool`!
    let psi : (W → Bool) → ℝ := fun ξ =>
      if ξ ⟨0, h0W⟩ = b then ∫ y0 in Ib, L * (chordSum (extendWindow W ξ) y0 - μ) ^ 2 else 0
    have hpsi_eq : ∀ ω : ℤ → Bool,
        Ab.indicator (fun ω => ∫ y0 in Ib, L * (chordSum ω y0 - μ) ^ 2) ω = psi (W.restrict ω) := by
      intro ω
      by_cases hω : ω ∈ Ab
      · have hω' : ω 0 = b := hω
        have hr0 : (W.restrict ω) ⟨0, h0W⟩ = b := hω'
        rw [Set.indicator_of_mem hω]
        dsimp only [psi]
        simp only [hr0, ↓reduceIte]
        apply setIntegral_congr_fun measurableSet_Ico
        intro y0 hy0
        dsimp only
        rw [← hchordSum_eq ω y0 hy0, ← hchordSum_eq (extendWindow W (W.restrict ω)) y0 hy0]
        have heqW : ∀ n ∈ W, ω n = extendWindow W (W.restrict ω) n := fun n hn => by
          unfold extendWindow; simp only [hn, ↓reduceDIte]; rfl
        rw [horizAvgBallCountAt_eq_of_eqOn_Icc R y0 hR0 hy0.1 (le_trans (le_of_lt hy0.2) (blockHeight_le_hB b))
            ω (extendWindow W (W.restrict ω)) heqW]
      · have hω' : ω 0 ≠ b := hω
        have hr0 : (W.restrict ω) ⟨0, h0W⟩ ≠ b := hω'
        rw [Set.indicator_of_notMem hω]
        dsimp only [psi]
        simp only [hr0, ↓reduceIte]
    have hpsi_int : Integrable (fun ω : ℤ → Bool => psi (W.restrict ω)) iidSeqMeasure := by
      have hmeas : Measurable (fun ω : ℤ → Bool => psi (W.restrict ω)) :=
        (measurable_of_countable psi).comp (Finset.measurable_restrict W)
      obtain ⟨Bpsi, hBpsi⟩ : ∃ Bpsi : ℝ, ∀ ξ : W → Bool, ‖psi ξ‖ ≤ Bpsi :=
        ⟨∑ ξ : W → Bool, ‖psi ξ‖, fun ξ => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ ξ)⟩
      exact Integrable.of_bound hmeas.aestronglyMeasurable Bpsi (ae_of_all _ (fun ω => hBpsi (W.restrict ω)))
    have hlhs_int : IntegrableOn (fun ω : ℤ → Bool => ∫ y0 in Ib, L * (chordSum ω y0 - μ) ^ 2) Ab iidSeqMeasure := by
      rw [← integrable_indicator_iff hAb_meas]
      have hfun_eq : Ab.indicator (fun ω : ℤ → Bool => ∫ y0 in Ib, L * (chordSum ω y0 - μ) ^ 2) =
          fun ω => psi (W.restrict ω) := funext hpsi_eq
      rw [hfun_eq]
      exact hpsi_int
    have hF_int_Sb' : Integrable F
        ((iidSeqMeasure.restrict Ab).prod ((volume.prod volume).restrict (Set.Ico (0 : ℝ) L ×ˢ Ib))) := by
      rwa [Measure.prod_restrict]
    have hrhs_int_ω : IntegrableOn (fun ω : ℤ → Bool => ∫ p in (Set.Ico (0 : ℝ) L ×ˢ Ib), F (ω, p) ∂(volume.prod volume))
        Ab iidSeqMeasure :=
      hF_int_Sb'.integral_prod_left
    have hstep2 : ∫ ω in Ab, (∫ y0 in Ib, L * (chordSum ω y0 - μ) ^ 2) ∂iidSeqMeasure ≤
        ∫ ω in Ab, (∫ p in (Set.Ico (0 : ℝ) L ×ˢ Ib), F (ω, p) ∂(volume.prod volume)) ∂iidSeqMeasure :=
      setIntegral_mono_on hlhs_int hrhs_int_ω hAb_meas hω_le
    -- Step 3: Evaluate the LHS via `integral_restrict_infinitePi`, swap finite sum into `∫ y0`, apply `window_conditioned_var_ge`!
    have hreduce : ∫ ω in Ab, (∫ y0 in Ib, L * (chordSum ω y0 - μ) ^ 2) ∂iidSeqMeasure =
        (∑ ξ : W → Bool, psi ξ) / (2 ^ W.card : ℝ) := by
      rw [← integral_indicator hAb_meas]
      simp_rw [hpsi_eq]
      unfold iidSeqMeasure
      rw [MeasureTheory.integral_restrict_infinitePi (μ := fun _ : ℤ => bernHalf)
            (measurable_of_countable psi).aestronglyMeasurable,
          integral_measure_pi_bernHalf]
    have hswap : (∑ ξ : W → Bool, psi ξ) / (2 ^ W.card : ℝ) =
        ∫ y0 in Ib, L * ((∑ ξ : W → Bool,
          if ξ ⟨0, h0W⟩ = b then (chordSum (extendWindow W ξ) y0 - μ) ^ 2 else 0) / (2 ^ W.card : ℝ)) := by
      have hterm_int : ∀ ξ : W → Bool,
          IntegrableOn (fun y0 : ℝ => if ξ ⟨0, h0W⟩ = b then L * (chordSum (extendWindow W ξ) y0 - μ) ^ 2 else 0)
            Ib volume := by
        intro ξ
        by_cases hξ : ξ ⟨0, h0W⟩ = b
        · simp only [hξ, ↓reduceIte]; exact hchordSum_int _
        · simp only [hξ, ↓reduceIte]; exact integrableOn_zero
      have hpsi_as_int : ∀ ξ : W → Bool,
          psi ξ = ∫ y0 in Ib, (if ξ ⟨0, h0W⟩ = b then L * (chordSum (extendWindow W ξ) y0 - μ) ^ 2 else 0) := by
        intro ξ; dsimp only [psi]
        by_cases hξ : ξ ⟨0, h0W⟩ = b
        · simp only [hξ, ↓reduceIte]
        · simp only [hξ, ↓reduceIte, integral_zero]
      simp_rw [hpsi_as_int]
      rw [← integral_finsetSum _ (fun ξ _ => hterm_int ξ), ← integral_div]
      apply setIntegral_congr_fun measurableSet_Ico
      intro y0 _
      dsimp only
      have hfactor : ∑ ξ : W → Bool, (if ξ ⟨0, h0W⟩ = b then L * (chordSum (extendWindow W ξ) y0 - μ) ^ 2 else 0) =
          L * ∑ ξ : W → Bool, (if ξ ⟨0, h0W⟩ = b then (chordSum (extendWindow W ξ) y0 - μ) ^ 2 else 0) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ξ _; split_ifs <;> ring
      rw [hfactor, mul_div_assoc]
    have hconst_le : L * blockHeight b * ((1 / 2 : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4)) ≤
        ∫ y0 in Ib, L * ((∑ ξ : W → Bool,
          if ξ ⟨0, h0W⟩ = b then (chordSum (extendWindow W ξ) y0 - μ) ^ 2 else 0) / (2 ^ W.card : ℝ)) := by
      have hfin_Ib : volume Ib < ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
      have hconst_eval : ∫ _y0 in Ib, (L * ((1 / 2 : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4))) =
          L * blockHeight b * ((1 / 2 : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4)) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico, sub_zero,
            ENNReal.toReal_ofReal (blockHeight_pos b).le]; ring
      rw [← hconst_eval]
      have hrhs_int_y : IntegrableOn (fun y0 : ℝ => L * ((∑ ξ : W → Bool,
            if ξ ⟨0, h0W⟩ = b then (chordSum (extendWindow W ξ) y0 - μ) ^ 2 else 0) / (2 ^ W.card : ℝ)))
          Ib volume := by
        have hcont : Continuous (fun y0 : ℝ => L * ((∑ ξ : W → Bool,
            if ξ ⟨0, h0W⟩ = b then (chordSum (extendWindow W ξ) y0 - μ) ^ 2 else 0) / (2 ^ W.card : ℝ))) := by
          refine continuous_const.mul ((hfinset_cont _ _ (fun ξ _ => ?_)).div_const _)
          by_cases hξ : ξ ⟨0, h0W⟩ = b
          · simp only [hξ, ↓reduceIte]; exact ((hchordSum_cont _).sub continuous_const).pow 2
          · simp only [hξ, ↓reduceIte]; exact continuous_const
        exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
      apply setIntegral_mono_on (integrableOn_const hfin_Ib.ne) hrhs_int_y measurableSet_Ico
      intro y0 hy0
      apply mul_le_mul_of_nonneg_left _ (le_of_lt L_pos)
      have hw := window_conditioned_var_ge R hR μ b y0 hy0.1 hy0.2
      dsimp only at hw
      have hsum_congr :
          ∑ ξ : W → Bool, (if ξ ⟨0, h0W⟩ = b then (horizAvgBallCountAt (extendWindow W ξ) y0 R - μ) ^ 2 else 0) =
          ∑ ξ : W → Bool, (if ξ ⟨0, h0W⟩ = b then (chordSum (extendWindow W ξ) y0 - μ) ^ 2 else 0) := by
        apply Finset.sum_congr rfl; intro ξ _
        rw [hchordSum_eq (extendWindow W ξ) y0 hy0]
      rwa [hsum_congr] at hw
    linarith only [hstep2, hreduce, hswap, hconst_le]
  -- Sum the two disjoint branches `false` and `true` and cancel `statNormConst`!
  rw [statMeasure_integral_eq, statDomain_eq_union]
  have hdisj : Disjoint
      ({ω : ℤ → Bool | ω 0 = false} ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) hA))
      ({ω : ℤ → Bool | ω 0 = true}  ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) hB)) := by
    rw [Set.disjoint_left]; rintro ⟨ω, x0, y0⟩ ⟨h1, _⟩ ⟨h2, _⟩
    have h1' : ω 0 = false := h1; have h2' : ω 0 = true := h2; rw [h1'] at h2'; cases h2'
  have hm_t : MeasurableSet ({ω : ℤ → Bool | ω 0 = true} ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) hB)) :=
    (measurableSet_eval_zero true).prod (measurableSet_Ico.prod measurableSet_Ico)
  have hF_f : IntegrableOn F ({ω : ℤ → Bool | ω 0 = false} ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) hA)) statAmbientMeasure :=
    hF_int_dom.mono_set (by rw [statDomain_eq_union]; exact Set.subset_union_left)
  have hF_t : IntegrableOn F ({ω : ℤ → Bool | ω 0 = true} ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) hB)) statAmbientMeasure :=
    hF_int_dom.mono_set (by rw [statDomain_eq_union]; exact Set.subset_union_right)
  rw [setIntegral_union hdisj hm_t hF_f hF_t]
  have hbf : L * hA * ((1 / 2 : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4)) ≤
      ∫ z in ({ω : ℤ → Bool | ω 0 = false} ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) hA)), F z ∂statAmbientMeasure :=
    hbranch_ge false
  have hbt : L * hB * ((1 / 2 : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4)) ≤
      ∫ z in ({ω : ℤ → Bool | ω 0 = true} ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) hB)), F z ∂statAmbientMeasure :=
    hbranch_ge true
  have hsum_branches :
      statNormConst * ((m : ℝ) * (R / 4) ^ 2 / 4) ≤
      (∫ z in ({ω : ℤ → Bool | ω 0 = false} ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) hA)), F z ∂statAmbientMeasure) +
      (∫ z in ({ω : ℤ → Bool | ω 0 = true}  ×ˢ (Set.Ico (0 : ℝ) L ×ˢ Set.Ico (0 : ℝ) hB)), F z ∂statAmbientMeasure) := by
    have heq : statNormConst * ((m : ℝ) * (R / 4) ^ 2 / 4) =
        L * hA * ((1 / 2 : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4)) +
        L * hB * ((1 / 2 : ℝ) * ((m : ℝ) * (R / 4) ^ 2 / 4)) := by
      unfold statNormConst; ring
    linarith only [heq, hbf, hbt]
  have hm_ge : R / 15 ≤ (m : ℝ) := by
    have h1 : R / (2 * hB) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h2 : R / 14 ≤ R / (2 * hB) :=
      div_le_div_of_nonneg_left hR0 (by linarith only [hB_pos]) (by linarith only [hhB7])
    linarith only [h1, h2, hR]
  have hcubic : (1 : ℝ) / 1000 * R ^ 3 ≤ (m : ℝ) * (R / 4) ^ 2 / 4 := by
    have h1 : (R / 15) * (R / 4) ^ 2 / 4 = R ^ 3 / 960 := by ring
    have h2 : (R / 15) * (R / 4) ^ 2 / 4 ≤ (m : ℝ) * (R / 4) ^ 2 / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_ge (sq_nonneg _)) (by norm_num)
    have hR3 : 0 ≤ R ^ 3 := by positivity
    linarith only [h1, h2, hR3]
  have hsn : 0 < statNormConst := statNormConst_pos
  have hdiv := mul_le_mul_of_nonneg_left hsum_branches (by positivity : (0 : ℝ) ≤ 1 / statNormConst)
  have hcancel : (1 / statNormConst) * (statNormConst * ((m : ℝ) * (R / 4) ^ 2 / 4)) =
      (m : ℝ) * (R / 4) ^ 2 / 4 := by
    field_simp [ne_of_gt statNormConst_pos]
  linarith only [hcubic, hdiv, hcancel]

/-- By full `ℝ²`-translation stationarity, the centered second moment of `N_Φ(B(v, R))`
is independent of the window center `v ∈ ℝ²`. -/
theorem stationary_bernoulli_var_eq_shift (v : Vec2) (R μ : ℝ) :
    ∫ z, ((ballCount (statPacking z) v R : ℝ) - μ) ^ 2 ∂statMeasure =
    ∫ z, ((ballCount (statPacking z) (0, 0) R : ℝ) - μ) ^ 2 ∂statMeasure := by
  have hmp := statMeasure_shift_measurePreserving v
  have hfun : (fun z => ((ballCount (statPacking z) v R : ℝ) - μ) ^ 2) =
      (fun z => ((ballCount (statPacking z) (0, 0) R : ℝ) - μ) ^ 2) ∘ statShift v := by
    ext z; rw [Function.comp_apply, ballCount_statPacking_shift]
  rw [hfun]
  have hm : AEStronglyMeasurable (fun z => ((ballCount (statPacking z) (0, 0) R : ℝ) - μ) ^ 2) statMeasure :=
    (((measurable_statBallCount_zero R).sub measurable_const).pow_const 2).aestronglyMeasurable
  have hmap := MeasureTheory.integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- Ensemble number variance `Var_P(N_Φ(B(0, R)))` of the stationary Bernoulli point process,
centered at its exact mean `𝔼_P[N_Φ(B(0, R))] = rhoBarRun * π * R²`. -/
def statBallCountVar (R : ℝ) : ℝ :=
  ∫ z, ((ballCount (statPacking z) (0, 0) R : ℝ) - rhoBarRun * Real.pi * R ^ 2) ^ 2 ∂statMeasure

/-- **Strict non-hyperuniformity of the stationary Bernoulli point process**:
`Var_P(N_Φ(B(0, R))) / R² → +∞` as `R → +∞`. -/
theorem stationary_bernoulli_not_hyperuniform :
    Filter.Tendsto (fun R : ℝ => statBallCountVar R / R ^ 2) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨max 100000000 (1000 * b + 1), fun R hR => ?_⟩
  have hR1 : 100000000 ≤ R := le_trans (le_max_left _ _) hR
  have hR2 : 1000 * b + 1 ≤ R := le_trans (le_max_right _ _) hR
  have hge : (1 : ℝ) / 1000 * R ^ 3 ≤ statBallCountVar R :=
    stationary_bernoulli_var_ge_cubic R hR1 (rhoBarRun * Real.pi * R ^ 2)
  have hR_pos : 0 < R := by linarith only [hR1]
  rw [le_div_iff₀ (sq_pos_of_pos hR_pos)]
  have h1 : b * R ^ 2 ≤ (1 : ℝ) / 1000 * R * R ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hR2]) (sq_nonneg R)
  have h2 : (1 : ℝ) / 1000 * R * R ^ 2 = (1 : ℝ) / 1000 * R ^ 3 := by ring
  linarith only [h1, h2, hge]

/-- **Headline Stationary Bernoulli Disproof (Proposition 3.6)**:
There exists a single, fixed, `ℝ²`-translation-stationary probability measure `statMeasure` on
unit-disk packings `statPacking z ⊆ ℝ²` such that:
1. Every realization `statPacking z` is an infinite, uniformly saturated, locally, collectively,
   globally strictly, strictly, and decaying-strictly jammed unit-disk packing;
2. The law is strictly stationary under every translation `v ∈ ℝ²` (`statShift v` preserves
   `statMeasure` and translates `statPacking z` by `-v`, so `N_Φ(B(v, R))` has `v`-independent law);
3. For every `v ∈ ℝ²` and `R ≥ 0`, `𝔼[N_Φ(B(v, R))] = rhoBarRun * π * R²`;
4. For every `R ≥ 10⁸`, every `v ∈ ℝ²`, and every `μ : ℝ`,
   `𝔼[(N_Φ(B(v, R)) - μ)²] ≥ (1 / 1000) * R³`, and hence `Var(N_Φ(B(0, R))) / R² → +∞`. -/
theorem disproof_stationary_bernoulli :
    statMeasure Set.univ = 1 ∧
    (∀ z : StatSample,
      (statPacking z).Infinite ∧
      IsSpherePacking (statPacking z) ∧
      IsUniformlySaturated (statPacking z) ∧
      IsSaturated (statPacking z) ∧
      IsLocallyJammed (statPacking z) ∧
      IsCollectivelyJammed (statPacking z) ∧
      IsGloballyStrictlyJammed (statPacking z) ∧
      IsStrictlyJammed (statPacking z) ∧
      (∀ M₀ : ℕ, 0 < M₀ → IsDecayingStrictlyJammed (statPacking z) ((M₀ : ℝ) * L))) ∧
    (∀ v : Vec2,
      MeasurePreserving (statShift v) statMeasure statMeasure ∧
      (∀ z : StatSample, statPacking (statShift v z) = translateSet v (statPacking z)) ∧
      (∀ R : ℝ, statMeasure.map (fun z => (ballCount (statPacking z) v R : ℝ)) =
        statMeasure.map (fun z => (ballCount (statPacking z) (0, 0) R : ℝ)))) ∧
    (∀ v : Vec2, ∀ R : ℝ, 0 ≤ R →
      ∫ z, (ballCount (statPacking z) v R : ℝ) ∂statMeasure = rhoBarRun * Real.pi * R ^ 2) ∧
    (∀ R : ℝ, 100000000 ≤ R → ∀ v : Vec2, ∀ μ : ℝ,
      (1 : ℝ) / 1000 * R ^ 3 ≤
        ∫ z, ((ballCount (statPacking z) v R : ℝ) - μ) ^ 2 ∂statMeasure) ∧
    Filter.Tendsto (fun R : ℝ => statBallCountVar R / R ^ 2) Filter.atTop Filter.atTop := by
  refine ⟨measure_univ,
    fun z => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := statPacking_universal z
      exact ⟨h1, h2, h3, h4, h5.1, h5.2.1, h5.2.2, h5, h6⟩,
    fun v => ⟨statMeasure_shift_measurePreserving v, statPacking_shift v, statMeasure_map_ballCount v⟩,
    statBallCount_mean,
    fun R hR v μ => by
      rw [stationary_bernoulli_var_eq_shift]
      exact stationary_bernoulli_var_ge_cubic R hR μ,
    stationary_bernoulli_not_hyperuniform⟩

end

end TorquatoStillinger

