module

public import TorquatoStillinger.Pisot.VdC

@[expose] public section


/-!
# Van der Corput derivative tests for a general periodic integrand

`g` continuous with antiderivative `G` bounded by `B` (e.g. `g = cos(2π·)`, `G = sin(2π·)/(2π)`).

* `vdcG1`: if `f'` is monotone and `|f'| ≥ λ` on `[a, b]`, then `|∫ g(f)| ≤ 4B/λ`;
* `vdcG2`: if `f'' ≥ m > 0` on `[a, b]`, then `|∫ g(f)| ≤ (2‖g‖ + 8B)/√m`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory intervalIntegral Set

section gen
variable {g G : ℝ → ℝ} (hgc : Continuous g) (hG : ∀ t, HasDerivAt G (g t) t) {B : ℝ}
  (hGB : ∀ t, |G t| ≤ B)
include hgc hG hGB

/-- **First-derivative test** (`f' ≥ λ > 0`, `f''` of constant sign). -/
theorem vdcG1_pos {f f' f'' : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hc : ContinuousOn f'' (Icc a b))
    (hpos : ∀ x ∈ Icc a b, lam ≤ f' x)
    (hsign : (∀ x ∈ Icc a b, 0 ≤ f'' x) ∨ (∀ x ∈ Icc a b, f'' x ≤ 0)) :
    |∫ x in a..b, g (f x)| ≤ 4 * B / lam := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hGB 0)
  have hne : ∀ x ∈ Icc a b, f' x ≠ 0 := fun x hx => ne_of_gt (lt_of_lt_of_le hlam (hpos x hx))
  set U : ℝ → ℝ := fun x => (f' x)⁻¹
  set U' : ℝ → ℝ := fun x => -f'' x / f' x ^ 2
  set V : ℝ → ℝ := fun x => G (f x)
  set V' : ℝ → ℝ := fun x => g (f x) * f' x
  have hU : ∀ x ∈ uIcc a b, HasDerivAt U (U' x) x := by
    rw [uIcc_of_le hab]; intro x hx; exact (hf' x hx).inv (hne x hx)
  have hV : ∀ x ∈ uIcc a b, HasDerivAt V (V' x) x := by
    rw [uIcc_of_le hab]; intro x hx; exact (hG (f x)).comp x (hf x hx)
  have hfc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hf'c : ContinuousOn f' (Icc a b) := fun x hx => (hf' x hx).continuousAt.continuousWithinAt
  have hU'c : ContinuousOn U' (Icc a b) :=
    (hc.neg).div (hf'c.pow 2) (fun x hx => pow_ne_zero 2 (hne x hx))
  have hV'c : ContinuousOn V' (Icc a b) := (hgc.comp_continuousOn hfc).mul hf'c
  have hU'i : IntervalIntegrable U' volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hU'c)
  have hV'i : IntervalIntegrable V' volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hV'c)
  have hparts := integral_mul_deriv_eq_deriv_mul hU hV hU'i hV'i
  have hlhs : ∫ x in a..b, U x * V' x = ∫ x in a..b, g (f x) := by
    apply integral_congr; rw [uIcc_of_le hab]; intro x hx
    simp only [U, V']; field_simp [hne x hx]
  rw [hlhs] at hparts
  rw [hparts]
  have hUb : ∀ x ∈ Icc a b, 0 < U x ∧ U x ≤ 1 / lam := by
    intro x hx
    have h1 := hpos x hx
    refine ⟨inv_pos.mpr (by linarith), ?_⟩
    simp only [U]; rw [one_div]; exact inv_anti₀ hlam h1
  have hVb : ∀ x, |V x| ≤ B := fun x => hGB _
  have hVc : ContinuousOn V (Icc a b) :=
    (continuous_iff_continuousAt.mpr (fun t => (hG t).continuousAt)).comp_continuousOn hfc
  have hFTC : ∫ x in a..b, U' x = U b - U a := integral_eq_sub_of_hasDerivAt hU hU'i
  have hUVi : IntervalIntegrable (fun x => U' x * V x) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hU'c.mul hVc)
  have hmid : |∫ x in a..b, U' x * V x| ≤ B * |U b - U a| := by
    rcases hsign with hs | hs
    · have hU'n : ∀ x ∈ Icc a b, U' x ≤ 0 := by
        intro x hx; simp only [U']
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hs x hx]) (sq_nonneg _)
      have lo : ∫ x in a..b, U' x * B ≤ ∫ x in a..b, U' x * V x := by
        apply integral_mono_on hab (hU'i.mul_const _) hUVi
        intro x hx; have := abs_le.mp (hVb x); nlinarith [hU'n x hx]
      have hi : ∫ x in a..b, U' x * V x ≤ ∫ x in a..b, -(U' x * B) := by
        apply integral_mono_on hab hUVi (hU'i.mul_const _).neg
        intro x hx; have := abs_le.mp (hVb x); simp only [Pi.neg_apply]; nlinarith [hU'n x hx]
      rw [intervalIntegral.integral_mul_const, hFTC] at lo
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, hFTC] at hi
      rw [abs_le]; constructor <;> cases abs_cases (U b - U a) <;> nlinarith
    · have hU'n : ∀ x ∈ Icc a b, 0 ≤ U' x := by
        intro x hx; simp only [U']
        exact div_nonneg (by linarith [hs x hx]) (sq_nonneg _)
      have lo : ∫ x in a..b, -(U' x * B) ≤ ∫ x in a..b, U' x * V x := by
        apply integral_mono_on hab (hU'i.mul_const _).neg hUVi
        intro x hx; have := abs_le.mp (hVb x); simp only [Pi.neg_apply]; nlinarith [hU'n x hx]
      have hi : ∫ x in a..b, U' x * V x ≤ ∫ x in a..b, U' x * B := by
        apply integral_mono_on hab hUVi (hU'i.mul_const _)
        intro x hx; have := abs_le.mp (hVb x); nlinarith [hU'n x hx]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, hFTC] at lo
      rw [intervalIntegral.integral_mul_const, hFTC] at hi
      rw [abs_le]; constructor <;> cases abs_cases (U b - U a) <;> nlinarith
  have hb := hUb b ⟨hab, le_rfl⟩; have ha := hUb a ⟨le_rfl, hab⟩
  have hdiff : |U b - U a| ≤ 1 / lam := by
    rw [abs_le]; constructor <;> linarith [ha.1, hb.1, ha.2, hb.2]
  calc |U b * V b - U a * V a - ∫ x in a..b, U' x * V x|
      ≤ |U b * V b| + |U a * V a| + |∫ x in a..b, U' x * V x| := by
        have h1 := abs_sub (U b * V b - U a * V a) (∫ x in a..b, U' x * V x)
        have h2 := abs_sub (U b * V b) (U a * V a)
        linarith
    _ ≤ 1 / lam * B + 1 / lam * B + B * (1 / lam) := by
        rw [abs_mul, abs_mul, abs_of_pos hb.1, abs_of_pos ha.1]
        have := mul_le_mul hb.2 (hVb b) (abs_nonneg _) (by positivity)
        have := mul_le_mul ha.2 (hVb a) (abs_nonneg _) (by positivity)
        have := mul_le_mul_of_nonneg_left hdiff hB
        linarith
    _ ≤ 4 * B / lam := by
        have : 0 ≤ B / lam := div_nonneg hB hlam.le
        rw [show 1 / lam * B = B / lam by ring, show B * (1 / lam) = B / lam by ring,
          show 4 * B / lam = 4 * (B / lam) by ring]; linarith

end gen

/-- First-derivative test with `f' ≤ -λ`. -/
theorem vdcG1_neg {g G : ℝ → ℝ} (hgc : Continuous g) (hG : ∀ t, HasDerivAt G (g t) t) {B : ℝ}
    (hGB : ∀ t, |G t| ≤ B) {f f' f'' : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hc : ContinuousOn f'' (Icc a b))
    (hneg : ∀ x ∈ Icc a b, f' x ≤ -lam)
    (hsign : (∀ x ∈ Icc a b, 0 ≤ f'' x) ∨ (∀ x ∈ Icc a b, f'' x ≤ 0)) :
    |∫ x in a..b, g (f x)| ≤ 4 * B / lam := by
  have e : ∫ x in a..b, g (f x) = ∫ x in a..b, (fun t => g (-t)) ((fun y => -f y) x) := by
    simp only [neg_neg]
  rw [e]
  refine vdcG1_pos (g := fun t => g (-t)) (G := fun t => -G (-t)) (hgc.comp continuous_neg)
    (fun t => by
      have h1 : HasDerivAt (fun s => G (-s)) (g (-t) * (-1)) t := (hG (-t)).comp t (hasDerivAt_neg t)
      convert h1.neg using 1; ring)
    (fun t => by simpa using hGB (-t)) hab hlam
    (f' := fun x => -f' x) (f'' := fun x => -f'' x)
    (fun x hx => (hf x hx).neg) (fun x hx => (hf' x hx).neg) hc.neg
    (fun x hx => by linarith [hneg x hx]) ?_
  rcases hsign with h | h
  · exact Or.inr (fun x hx => by linarith [h x hx])
  · exact Or.inl (fun x hx => by linarith [h x hx])

/-- **Second-derivative-type test**: `f' ≤ -λ` left of `c - δ` and `f' ≥ λ` right of `c + δ`. -/
theorem vdcG2 {g G : ℝ → ℝ} (hgc : Continuous g) (hG : ∀ t, HasDerivAt G (g t) t) {B Bg : ℝ}
    (hGB : ∀ t, |G t| ≤ B) (hgB : ∀ t, |g t| ≤ Bg) {f f' f'' : ℝ → ℝ} {a b lam c δ : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hc : ContinuousOn f'' (Icc a b))
    (hsign : (∀ x ∈ Icc a b, 0 ≤ f'' x) ∨ (∀ x ∈ Icc a b, f'' x ≤ 0))
    (hleft : ∀ x ∈ Icc a b, x ≤ c - δ → f' x ≤ -lam)
    (hright : ∀ x ∈ Icc a b, c + δ ≤ x → lam ≤ f' x) :
    |∫ x in a..b, g (f x)| ≤ 8 * B / lam + 2 * δ * Bg := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hGB 0)
  have hBg : 0 ≤ Bg := le_trans (abs_nonneg _) (hgB 0)
  set p := max a (min b (c - δ))
  set q := max p (min b (c + δ))
  have hap : a ≤ p := le_max_left _ _
  have hpb : p ≤ b := max_le hab (min_le_left _ _)
  have hpq : p ≤ q := le_max_left _ _
  have hqb : q ≤ b := max_le hpb (min_le_left _ _)
  have hfc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hint : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable (fun x => g (f x)) volume u v := by
    intro u v h1 h2 h3
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h2]
    exact hgc.comp_continuousOn (hfc.mono (Icc_subset_Icc h1 h3))
  rw [← integral_add_adjacent_intervals (hint a p le_rfl hap hpb) (hint p b hap hpb le_rfl),
    ← integral_add_adjacent_intervals (hint p q hap hpq hqb) (hint q b (le_trans hap hpq) hqb le_rfl)]
  have sub : ∀ u v, a ≤ u → v ≤ b → Icc u v ⊆ Icc a b := fun u v h1 h2 => Icc_subset_Icc h1 h2
  -- left piece
  have h1 : |∫ x in a..p, g (f x)| ≤ 4 * B / lam := by
    rcases eq_or_lt_of_le hap with h | h
    · rw [← h, integral_same, abs_zero]; positivity
    · have hp : p ≤ c - δ := by
        rcases le_total (min b (c - δ)) a with h' | h'
        · exfalso; have : p = a := max_eq_left h'; linarith
        · calc p = min b (c - δ) := max_eq_right h'
            _ ≤ c - δ := min_le_right _ _
      apply vdcG1_neg hgc hG hGB hap hlam (fun x hx => hf x (sub a p le_rfl hpb hx))
        (fun x hx => hf' x (sub a p le_rfl hpb hx)) (hc.mono (sub a p le_rfl hpb))
        (fun x hx => hleft x (sub a p le_rfl hpb hx) (le_trans hx.2 hp))
      rcases hsign with hs | hs
      · exact Or.inl (fun x hx => hs x (sub a p le_rfl hpb hx))
      · exact Or.inr (fun x hx => hs x (sub a p le_rfl hpb hx))
  -- middle piece
  have h2 : |∫ x in p..q, g (f x)| ≤ 2 * δ * Bg := by
    have hlen : q - p ≤ 2 * δ := by
      by_cases hqp : q = p
      · rw [hqp]; linarith
      have hm : p < min b (c + δ) := by
        by_contra hc'; push_neg at hc'
        exact hqp (max_eq_left hc')
      have hq' : q = min b (c + δ) := max_eq_right hm.le
      have hpm : min b (c - δ) ≤ p := le_max_right _ _
      rcases le_total b (c - δ) with h | h
      · rw [min_eq_left h] at hpm
        have := min_le_left b (c + δ); linarith
      · rw [min_eq_right h] at hpm
        have := min_le_right b (c + δ); linarith
    have := norm_integral_le_of_norm_le_const (a := p) (b := q) (C := Bg) (f := fun x => g (f x))
      (fun x _ => by rw [Real.norm_eq_abs]; exact hgB _)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ q - p)] at this
    calc _ ≤ Bg * (q - p) := this
      _ ≤ Bg * (2 * δ) := mul_le_mul_of_nonneg_left hlen hBg
      _ = 2 * δ * Bg := by ring
  -- right piece
  have h3 : |∫ x in q..b, g (f x)| ≤ 4 * B / lam := by
    rcases eq_or_lt_of_le hqb with h | h
    · rw [h, integral_same, abs_zero]; positivity
    · have hq : c + δ ≤ q := by
        rcases le_total (c + δ) b with h' | h'
        · calc c + δ = min b (c + δ) := (min_eq_right h').symm
            _ ≤ q := le_max_right _ _
        · exfalso
          have : b ≤ q := by
            calc b = min b (c + δ) := (min_eq_left h').symm
              _ ≤ q := le_max_right _ _
          linarith
      have hqa : a ≤ q := le_trans hap hpq
      apply vdcG1_pos hgc hG hGB hqb hlam (fun x hx => hf x (sub q b hqa le_rfl hx))
        (fun x hx => hf' x (sub q b hqa le_rfl hx)) (hc.mono (sub q b hqa le_rfl))
        (fun x hx => hright x (sub q b hqa le_rfl hx) (le_trans hq hx.1))
      rcases hsign with hs | hs
      · exact Or.inl (fun x hx => hs x (sub q b hqa le_rfl hx))
      · exact Or.inr (fun x hx => hs x (sub q b hqa le_rfl hx))
  have e1 := abs_add_le (∫ x in a..p, g (f x)) ((∫ x in p..q, g (f x)) + ∫ x in q..b, g (f x))
  have e2 := abs_add_le (∫ x in p..q, g (f x)) (∫ x in q..b, g (f x))
  have e3 : 8 * B / lam = 4 * B / lam + 4 * B / lam := by ring
  rw [e3]
  linarith

/-- A bound on all compact sub-intervals extends to the closed interval (integrand bounded by `Bg`). -/
lemma bound_of_interior' {h : ℝ → ℝ} {a b C Bg : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (hBg : 0 ≤ Bg)
    (hint : IntervalIntegrable h volume a b) (hh : ∀ x, |h x| ≤ Bg)
    (hsub : ∀ a' b', a < a' → a' ≤ b' → b' < b → |∫ x in a'..b', h x| ≤ C) :
    |∫ x in a..b, h x| ≤ C := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst heq; simp only [integral_same, abs_zero]; exact hC
  apply le_of_forall_pos_lt_add
  intro ε hε
  set η := min (ε / (2 * (Bg + 1))) ((b - a) / 4) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by linarith)
  have hη1 : η ≤ ε / (2 * (Bg + 1)) := min_le_left _ _
  have hη2 : η ≤ (b - a) / 4 := min_le_right _ _
  have hs : ∀ c d, a ≤ c → c ≤ d → d ≤ b → IntervalIntegrable h volume c d := by
    intro c d h1 h2 h3
    exact hint.mono_set (by rw [uIcc_of_le hab, uIcc_of_le h2]; exact Icc_subset_Icc h1 h3)
  have hsplit : ∫ x in a..b, h x =
      (∫ x in a..(a + η), h x) + (∫ x in (a + η)..(b - η), h x) + ∫ x in (b - η)..b, h x := by
    rw [integral_add_adjacent_intervals (hs _ _ le_rfl (by linarith) (by linarith))
        (hs _ _ (by linarith) (by linarith) (by linarith)),
      integral_add_adjacent_intervals (hs _ _ le_rfl (by linarith) (by linarith))
        (hs _ _ (by linarith) (by linarith) le_rfl)]
  have hedge : ∀ c d, c ≤ d → d - c ≤ η → |∫ x in c..d, h x| ≤ η * Bg := by
    intro c d hcd hdc
    have := norm_integral_le_of_norm_le_const (a := c) (b := d) (C := Bg) (f := h)
      (fun x _ => by rw [Real.norm_eq_abs]; exact hh x)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ d - c)] at this
    nlinarith
  have hm := hsub (a + η) (b - η) (by linarith) (by linarith) (by linarith)
  have he1 := hedge a (a + η) (by linarith) (by linarith)
  have he2 := hedge (b - η) b (by linarith) (by linarith)
  have hηB : η * Bg < ε / 2 := by
    have : η * Bg ≤ ε / (2 * (Bg + 1)) * Bg := mul_le_mul_of_nonneg_right hη1 hBg
    have : ε / (2 * (Bg + 1)) * Bg < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  rw [hsplit]
  calc _ ≤ |∫ x in a..(a + η), h x| + |∫ x in (a + η)..(b - η), h x| + |∫ x in (b - η)..b, h x| := by
        have := abs_add_le ((∫ x in a..(a + η), h x) + ∫ x in (a + η)..(b - η), h x)
          (∫ x in (b - η)..b, h x)
        have := abs_add_le (∫ x in a..(a + η), h x) (∫ x in (a + η)..(b - η), h x)
        linarith
    _ < C + ε := by linarith

end

end TorquatoStillinger
