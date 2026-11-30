module

public import TorquatoStillinger.Kendall.Parseval
public import TorquatoStillinger.NonHyperuniform
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section


/-!
# From the cell average to the box variance

For a rectangular crystal `X = bs + T₁ℤ × T₂ℤ` (injectively parametrised), the disk count is
`cKc` evaluated at the fractional parts; averaging over a large box is bounded by four times the
cell average, so Kendall's bound gives `boxSpatialVar X M ρ (|bs| π ρ² / (T₁T₂)) ≤ 4 C ρ`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Real Finset Function

/-! ### Periodic integrals -/

lemma per_int (φ : ℝ → ℝ) (hφ : Measurable φ) (C : ℝ) (hb : ∀ z, |φ z| ≤ C) {T : ℝ} (hT : 0 < T)
    (N : ℕ) :
    ∫ y in (-(N * T))..(N * T), φ (Int.fract (y / T)) = 2 * N * T * ∫ z in (0 : ℝ)..1, φ z := by
  set f : ℝ → ℝ := fun y => φ (Int.fract (y / T))
  have hper : Periodic f T := by
    intro y; simp only [f]
    rw [show (y + T) / T = y / T + 1 by field_simp, Int.fract_add_one]
  have hfm : Measurable f := hφ.comp (measurable_fract.comp (measurable_id.div_const T))
  have hi : ∀ t₁ t₂, IntervalIntegrable f volume t₁ t₂ := fun t₁ t₂ =>
    bounded_interval_integrable hfm C (fun y => hb _) t₁ t₂
  have h1 := hper.intervalIntegral_add_zsmul_eq (2 * N : ℤ) (-(N * T)) hi
  rw [show -(N * T) + ((2 * N : ℤ) : ℤ) • T = N * T by push_cast [zsmul_eq_mul]; ring] at h1
  rw [h1, hper.intervalIntegral_add_eq (-(N * T)) 0, zero_add]
  have h2 : ∫ y in (0 : ℝ)..T, f y = T * ∫ z in (0 : ℝ)..1, φ (Int.fract z) := by
    have := intervalIntegral.integral_comp_div (fun z => φ (Int.fract z)) (a := 0) (b := T) hT.ne'
    simp only [zero_div, div_self hT.ne', smul_eq_mul] at this
    exact this
  have h3 : ∫ z in (0 : ℝ)..1, φ (Int.fract z) = ∫ z in (0 : ℝ)..1, φ z := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne_real 1] with z hz hzI
    rw [uIoc_of_le zero_le_one] at hzI
    rw [Int.fract_eq_self.mpr ⟨hzI.1.le, lt_of_le_of_ne hzI.2 hz⟩]
  rw [h2, h3]; push_cast [zsmul_eq_mul]; ring

lemma per_int2 (h : ℝ → ℝ → ℝ) (hh : Measurable (uncurry h)) (C : ℝ) (hb : ∀ x y, |h x y| ≤ C)
    {T₁ T₂ : ℝ} (h1 : 0 < T₁) (h2 : 0 < T₂) (N₁ N₂ : ℕ) :
    ∫ x in (-(N₁ * T₁))..(N₁ * T₁), ∫ y in (-(N₂ * T₂))..(N₂ * T₂),
        h (Int.fract (x / T₁)) (Int.fract (y / T₂)) =
      (2 * N₁ * T₁) * (2 * N₂ * T₂) * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h x y := by
  have inner : ∀ a : ℝ, ∫ y in (-(N₂ * T₂))..(N₂ * T₂), h a (Int.fract (y / T₂)) =
      2 * N₂ * T₂ * ∫ z in (0 : ℝ)..1, h a z := fun a =>
    per_int (h a) (hh.comp (measurable_const.prodMk measurable_id)) C (hb a) h2 N₂
  simp_rw [inner]
  rw [intervalIntegral.integral_const_mul]
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hb 0 0)
  rw [per_int (fun a => ∫ z in (0 : ℝ)..1, h a z) (meas_param h hh zero_le_one) C (fun a => by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := C) (f := h a)
        (fun y _ => by rw [Real.norm_eq_abs]; exact hb a y)
      simpa using this) h1 N₁]
  ring

lemma box_integrableOn (Φ : ℝ × ℝ → ℝ) (hΦ : Measurable Φ) (C : ℝ) (hC : ∀ p, |Φ p| ≤ C)
    (a b c d : ℝ) : IntegrableOn Φ (Icc a b ×ˢ Icc c d) := by
  have : IsFiniteMeasure (volume.restrict (Icc a b ×ˢ Icc c d)) :=
    isFiniteMeasure_restrict.mpr (by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (by simp))
  exact Integrable.of_bound hΦ.aestronglyMeasurable C (ae_of_all _ (fun p => by
    rw [Real.norm_eq_abs]; exact hC p))

/-- Box integral of a doubly periodic nonnegative function. -/
lemma box_le_cells (h : ℝ → ℝ → ℝ) (hh : Measurable (uncurry h)) (C : ℝ) (hb : ∀ x y, |h x y| ≤ C)
    (h0 : ∀ x y, 0 ≤ h x y) {T₁ T₂ : ℝ} (h1 : 0 < T₁) (h2 : 0 < T₂) {M : ℝ} (hM1 : T₁ ≤ M)
    (hM2 : T₂ ≤ M) :
    (1 / (2 * M) ^ 2) * ∫ p in Icc (-M) M ×ˢ Icc (-M) M,
        h (Int.fract (p.1 / T₁)) (Int.fract (p.2 / T₂)) ≤
      4 * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h x y := by
  set G : ℝ × ℝ → ℝ := fun p => h (Int.fract (p.1 / T₁)) (Int.fract (p.2 / T₂))
  have hGm : Measurable G := hh.comp
    ((measurable_fract.comp (measurable_fst.div_const T₁)).prodMk
      (measurable_fract.comp (measurable_snd.div_const T₂)))
  have hGb : ∀ p, |G p| ≤ C := fun p => hb _ _
  have hM0 : 0 < M := lt_of_lt_of_le h1 hM1
  set N₁ := ⌈M / T₁⌉₊
  set N₂ := ⌈M / T₂⌉₊
  have hA1 : M ≤ N₁ * T₁ := by
    have := Nat.le_ceil (M / T₁); rw [div_le_iff₀ h1] at this; exact this
  have hA2 : M ≤ N₂ * T₂ := by
    have := Nat.le_ceil (M / T₂); rw [div_le_iff₀ h2] at this; exact this
  have hN1 : (N₁ : ℝ) * T₁ ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (div_nonneg hM0.le h1.le)
    have h' : (N₁ : ℝ) < M / T₁ + 1 := this
    have : (N₁ : ℝ) * T₁ < (M / T₁ + 1) * T₁ := mul_lt_mul_of_pos_right h' h1
    rw [add_mul, div_mul_cancel₀ _ h1.ne', one_mul] at this; linarith
  have hN2 : (N₂ : ℝ) * T₂ ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (div_nonneg hM0.le h2.le)
    have h' : (N₂ : ℝ) < M / T₂ + 1 := this
    have : (N₂ : ℝ) * T₂ < (M / T₂ + 1) * T₂ := mul_lt_mul_of_pos_right h' h2
    rw [add_mul, div_mul_cancel₀ _ h2.ne', one_mul] at this; linarith
  have hsub : ∫ p in Icc (-M) M ×ˢ Icc (-M) M, G p ≤
      ∫ p in Icc (-(N₁ * T₁)) (N₁ * T₁) ×ˢ Icc (-(N₂ * T₂)) (N₂ * T₂), G p := by
    refine setIntegral_mono_set (box_integrableOn G hGm C hGb _ _ _ _)
      (ae_of_all _ (fun p => h0 _ _)) (Filter.Eventually.of_forall ?_)
    intro p hp
    simp only [Set.mem_prod, Set.mem_Icc] at hp ⊢
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hiter : ∫ p in Icc (-(N₁ * T₁)) (N₁ * T₁) ×ˢ Icc (-(N₂ * T₂)) (N₂ * T₂), G p =
      ∫ x in (-(N₁ * T₁))..(N₁ * T₁), ∫ y in (-(N₂ * T₂))..(N₂ * T₂),
        h (Int.fract (x / T₁)) (Int.fract (y / T₂)) := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by
      rw [← Measure.volume_eq_prod]; exact box_integrableOn G hGm C hGb _ _ _ _)]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by
      have : (0 : ℝ) ≤ N₁ * T₁ := by positivity
      linarith)]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by
      have : (0 : ℝ) ≤ N₂ * T₂ := by positivity
      linarith)]
  rw [hiter, per_int2 h hh C hb h1 h2 N₁ N₂] at hsub
  have hI0 : 0 ≤ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h x y :=
    intervalIntegral.integral_nonneg zero_le_one (fun x _ =>
      intervalIntegral.integral_nonneg zero_le_one (fun y _ => h0 x y))
  have hfac : (2 * N₁ * T₁) * (2 * N₂ * T₂) ≤ 4 * (2 * M) ^ 2 := by
    have : 0 ≤ (N₁ : ℝ) * T₁ := by positivity
    have : 0 ≤ (N₂ : ℝ) * T₂ := by positivity
    nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  calc ∫ p in Icc (-M) M ×ˢ Icc (-M) M, G p
      ≤ (2 * N₁ * T₁) * (2 * N₂ * T₂) * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h x y := hsub
    _ ≤ 4 * (2 * M) ^ 2 * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h x y :=
        mul_le_mul_of_nonneg_right hfac hI0
    _ = _ := by ring

/-! ### Rectangular crystals -/

/-- The crystal `bs + T₁ℤ × T₂ℤ`. -/
def latticeSet (bs : Finset (ℝ × ℝ)) (T₁ T₂ : ℝ) : Set Vec2 :=
  {p | ∃ b ∈ bs, ∃ m₁ m₂ : ℤ, p = (b.1 + m₁ * T₁, b.2 + m₂ * T₂)}

/-- Injectivity of the parametrisation `(b, m) ↦ b + (m₁T₁, m₂T₂)`. -/
def LatInj (bs : Finset (ℝ × ℝ)) (T₁ T₂ : ℝ) : Prop :=
  ∀ b ∈ bs, ∀ b' ∈ bs, ∀ m₁ m₂ m₁' m₂' : ℤ,
    ((b.1 + m₁ * T₁, b.2 + m₂ * T₂) : ℝ × ℝ) = (b'.1 + m₁' * T₁, b'.2 + m₂' * T₂) →
      b = b' ∧ m₁ = m₁' ∧ m₂ = m₂'

variable {bs : Finset (ℝ × ℝ)} {T₁ T₂ ρ : ℝ} {K : ℕ}

lemma int_range {T x b ρ : ℝ} {K : ℕ} {m : ℤ} (hT : 0 < T) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hK : ρ + |b| ≤ K * T) (hm : (T * x - b - m * T) ^ 2 ≤ ρ ^ 2) (hρ : 0 ≤ ρ) :
    -(K : ℤ) ≤ m ∧ m ≤ K := by
  have h := abs_le_of_sq_le_sq' hm hρ
  have hb := abs_nonneg b
  have hb1 := neg_abs_le b
  have hb2 := le_abs_self b
  have hTx : T * x < T := by nlinarith
  have hTx0 : 0 ≤ T * x := by positivity
  have hlo : -(K : ℝ) ≤ m := by
    by_contra hc; push Not at hc
    have : (m : ℝ) * T < -(K : ℝ) * T := mul_lt_mul_of_pos_right hc hT
    nlinarith
  have hhi : (m : ℝ) < K + 1 := by
    by_contra hc; push Not at hc
    have : ((K : ℝ) + 1) * T ≤ (m : ℝ) * T := mul_le_mul_of_nonneg_right hc hT.le
    nlinarith
  constructor
  · exact_mod_cast hlo
  · have : m < (K : ℤ) + 1 := by exact_mod_cast hhi
    omega

/-- The disk count of a crystal is `cKc` at the fractional coordinates. -/
theorem ballCount_crystal (h1 : 0 < T₁) (h2 : 0 < T₂) (hρ : 0 ≤ ρ) (hinj : LatInj bs T₁ T₂)
    (hKc : ∀ b ∈ bs, ρ + |b.1| ≤ K * T₁ ∧ ρ + |b.2| ≤ K * T₂) (u : Vec2) :
    (ballCount (latticeSet bs T₁ T₂) u ρ : ℝ) =
      cKc bs T₁ T₂ ρ K (Int.fract (u.1 / T₁)) (Int.fract (u.2 / T₂)) := by
  set x := Int.fract (u.1 / T₁)
  set y := Int.fract (u.2 / T₂)
  set n₁ := ⌊u.1 / T₁⌋
  set n₂ := ⌊u.2 / T₂⌋
  have hx : T₁ * x = u.1 - n₁ * T₁ := by
    simp only [x, n₁, Int.fract]; field_simp
  have hy : T₂ * y = u.2 - n₂ * T₂ := by
    simp only [y, n₂, Int.fract]; field_simp
  have hx0 : 0 ≤ x := Int.fract_nonneg _
  have hx1 : x < 1 := Int.fract_lt_one _
  have hy0 : 0 ≤ y := Int.fract_nonneg _
  have hy1 : y < 1 := Int.fract_lt_one _
  set I := Finset.Icc (-(K : ℤ)) K
  set P : (ℝ × ℝ) × ℤ × ℤ → Prop := fun q =>
    (T₁ * x - q.1.1 - q.2.1 * T₁) ^ 2 + (T₂ * y - q.1.2 - q.2.2 * T₂) ^ 2 ≤ ρ ^ 2 with hP
  set S := (bs ×ˢ (I ×ˢ I)).filter P
  set f : (ℝ × ℝ) × ℤ × ℤ → Vec2 := fun q =>
    (q.1.1 + ((q.2.1 + n₁ : ℤ) : ℝ) * T₁, q.1.2 + ((q.2.2 + n₂ : ℤ) : ℝ) * T₂) with hf
  have hcK : cKc bs T₁ T₂ ρ K x y = (S.card : ℝ) := by
    rw [Finset.natCast_card_filter, Finset.sum_product]
    unfold cKc
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_product]
    rfl
  have hset : ballSet (latticeSet bs T₁ T₂) u ρ = f '' (S : Set ((ℝ × ℝ) × ℤ × ℤ)) := by
    ext p
    simp only [ballSet, closedDisk, latticeSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image,
      Finset.coe_filter, S]
    constructor
    · rintro ⟨⟨b, hb, k₁, k₂, rfl⟩, hd⟩
      unfold distSq normSq dot vsub at hd
      simp only at hd
      have e : (T₁ * x - b.1 - ((k₁ - n₁ : ℤ) : ℝ) * T₁) ^ 2 + (T₂ * y - b.2 - ((k₂ - n₂ : ℤ) : ℝ) * T₂) ^ 2 =
          (b.1 + k₁ * T₁ - u.1) * (b.1 + k₁ * T₁ - u.1) + (b.2 + k₂ * T₂ - u.2) * (b.2 + k₂ * T₂ - u.2) := by
        rw [hx, hy]; push_cast; ring
      have hP' : (T₁ * x - b.1 - ((k₁ - n₁ : ℤ) : ℝ) * T₁) ^ 2 + (T₂ * y - b.2 - ((k₂ - n₂ : ℤ) : ℝ) * T₂) ^ 2
          ≤ ρ ^ 2 := by rw [e]; exact hd
      have r1 := int_range h1 hx0 hx1 (hKc b hb).1
        (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hP') hρ
      have r2 := int_range h2 hy0 hy1 (hKc b hb).2
        (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hP') hρ
      refine ⟨(b, k₁ - n₁, k₂ - n₂), ⟨?_, hP'⟩, ?_⟩
      · simp only [Finset.mem_product, I, Finset.mem_Icc]; exact ⟨hb, r1, r2⟩
      · simp only [hf]; congr 2 <;> simp
    · rintro ⟨q, ⟨hq, hPq⟩, rfl⟩
      simp only [Finset.mem_product] at hq
      refine ⟨⟨q.1, hq.1, q.2.1 + n₁, q.2.2 + n₂, rfl⟩, ?_⟩
      unfold distSq normSq dot vsub
      simp only [hf]
      have e : (q.1.1 + ((q.2.1 + n₁ : ℤ) : ℝ) * T₁ - u.1) * (q.1.1 + ((q.2.1 + n₁ : ℤ) : ℝ) * T₁ - u.1) +
          (q.1.2 + ((q.2.2 + n₂ : ℤ) : ℝ) * T₂ - u.2) * (q.1.2 + ((q.2.2 + n₂ : ℤ) : ℝ) * T₂ - u.2) =
          (T₁ * x - q.1.1 - q.2.1 * T₁) ^ 2 + (T₂ * y - q.1.2 - q.2.2 * T₂) ^ 2 := by
        rw [hx, hy]; push_cast; ring
      rw [e]; exact hPq
  have hinjOn : Set.InjOn f (S : Set ((ℝ × ℝ) × ℤ × ℤ)) := by
    intro q hq q' hq' hqq
    simp only [S, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hq hq'
    have := hinj q.1 hq.1.1 q'.1 hq'.1.1 _ _ _ _ hqq
    obtain ⟨hb, hm1, hm2⟩ := this
    exact Prod.ext hb (Prod.ext (by omega) (by omega))
  unfold ballCount
  rw [hset, hinjOn.ncard_image, Set.ncard_coe_finset, hcK]

/-- **Kendall's bound for a crystal, box version.** -/
theorem crystal_boxVar (h1 : 0 < T₁) (h2 : 0 < T₂) (hρ : 0 < ρ) (hinj : LatInj bs T₁ T₂)
    {M : ℝ} (hM1 : T₁ ≤ M) (hM2 : T₂ ≤ M) :
    boxSpatialVar (latticeSet bs T₁ T₂) M ρ (bs.card * (π * ρ ^ 2) / (T₁ * T₂)) ≤
      4 * (kendallC bs.card T₁ T₂ * ρ) := by
  set B := ∑ b ∈ bs, (|b.1| + |b.2|)
  have hB : ∀ b ∈ bs, |b.1| ≤ B ∧ |b.2| ≤ B := by
    intro b hb
    have := Finset.single_le_sum (f := fun b : ℝ × ℝ => |b.1| + |b.2|)
      (fun b _ => by positivity) hb
    exact ⟨by linarith [abs_nonneg b.2], by linarith [abs_nonneg b.1]⟩
  set K := ⌈(ρ + B) / T₁⌉₊ + ⌈(ρ + B) / T₂⌉₊
  have hK1 : ρ + B ≤ K * T₁ := by
    have := Nat.le_ceil ((ρ + B) / T₁)
    rw [div_le_iff₀ h1] at this
    have : (⌈(ρ + B) / T₁⌉₊ : ℝ) ≤ K := by simp only [K]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈(ρ + B) / T₂⌉₊]
    nlinarith
  have hK2 : ρ + B ≤ K * T₂ := by
    have := Nat.le_ceil ((ρ + B) / T₂)
    rw [div_le_iff₀ h2] at this
    have : (⌈(ρ + B) / T₂⌉₊ : ℝ) ≤ K := by simp only [K]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈(ρ + B) / T₁⌉₊]
    nlinarith
  have hKc : ∀ b ∈ bs, ρ + |b.1| ≤ K * T₁ ∧ ρ + |b.2| ≤ K * T₂ := fun b hb =>
    ⟨by linarith [(hB b hb).1], by linarith [(hB b hb).2]⟩
  have hK : ∀ b ∈ bs, (-b.1 - K * T₁ ≤ -ρ ∧ ρ ≤ -b.1 + (K + 1) * T₁) ∧
      (-b.2 - K * T₂ ≤ -ρ ∧ ρ ≤ -b.2 + (K + 1) * T₂) := by
    intro b hb
    obtain ⟨c1, c2⟩ := hKc b hb
    have := neg_abs_le b.1; have := le_abs_self b.1
    have := neg_abs_le b.2; have := le_abs_self b.2
    refine ⟨⟨by linarith, by nlinarith⟩, ⟨by linarith, by nlinarith⟩⟩
  set μ := bs.card * (π * ρ ^ 2) / (T₁ * T₂)
  have e : ∀ p : ℝ × ℝ, ((ballCount (latticeSet bs T₁ T₂) p ρ : ℝ) - μ) ^ 2 =
      (fun x y => fK bs T₁ T₂ ρ K x y ^ 2) (Int.fract (p.1 / T₁)) (Int.fract (p.2 / T₂)) := by
    intro p
    rw [ballCount_crystal h1 h2 hρ.le hinj hKc p]
    rfl
  unfold boxSpatialVar
  simp only [e]
  have hcb : ∀ x y, |cKc bs T₁ T₂ ρ K x y| ≤ bs.card * ((2 * K + 1) * (2 * K + 1)) := by
    intro x y
    have := cK_bounds (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) x y
    rw [abs_of_nonneg this.1]; exact this.2
  have hμ : 0 ≤ μ := by positivity
  have hfb : ∀ x y, |fK bs T₁ T₂ ρ K x y ^ 2| ≤ (bs.card * ((2 * K + 1) * (2 * K + 1)) + μ) ^ 2 := by
    intro x y
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    unfold fK
    calc |cKc bs T₁ T₂ ρ K x y - μ| ≤ |cKc bs T₁ T₂ ρ K x y| + |μ| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg hμ]; linarith [hcb x y]
  have hm : Measurable (uncurry fun x y => fK bs T₁ T₂ ρ K x y ^ 2) := by
    show Measurable (fun p : ℝ × ℝ => (cKc bs T₁ T₂ ρ K p.1 p.2 - μ) ^ 2)
    exact ((cK_meas (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K)).sub_const μ).pow_const 2
  refine (box_le_cells (fun x y => fK bs T₁ T₂ ρ K x y ^ 2) hm _ hfb (fun x y => sq_nonneg _)
    h1 h2 hM1 hM2).trans ?_
  have := kendall_crystal h1 h2 hρ hK
  linarith

end

end TorquatoStillinger
