module

public import TorquatoStillinger.Pisot.Sawtooth
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section


/-!
# Van der Corput-type derivative tests for the sawtooth correlation `κ`

* `vdc1`: if `f' ≥ λ > 0` on `[a, b]` and `f''` has constant sign, then
  `|∫_a^b κ(f)| ≤ 1/(16 λ)` (integration by parts against the periodic antiderivative `Π`).
* `vdc1_abs`: the same under `f' ≥ λ` or `f' ≤ -λ` (κ is even).
* `split_at`: splitting an integral at an arbitrary point, with one-sided hypotheses.
* `bound_of_interior`: a bound valid on all compact sub-intervals extends to `[a, b]`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory intervalIntegral Set

lemma kap_comp_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun x => kap (f x)) volume a b :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact kap_continuous.comp_continuousOn hf)

/-- **First-derivative test.** -/
theorem vdc1 {f f' f'' : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hc : ContinuousOn f'' (Icc a b))
    (hpos : ∀ x ∈ Icc a b, lam ≤ f' x)
    (hsign : (∀ x ∈ Icc a b, 0 ≤ f'' x) ∨ (∀ x ∈ Icc a b, f'' x ≤ 0)) :
    |∫ x in a..b, kap (f x)| ≤ 1 / (16 * lam) := by
  have hne : ∀ x ∈ Icc a b, f' x ≠ 0 := fun x hx => ne_of_gt (lt_of_lt_of_le hlam (hpos x hx))
  set U : ℝ → ℝ := fun x => (f' x)⁻¹
  set U' : ℝ → ℝ := fun x => -f'' x / f' x ^ 2
  set V : ℝ → ℝ := fun x => PiK (f x)
  set V' : ℝ → ℝ := fun x => kap (f x) * f' x
  have hU : ∀ x ∈ uIcc a b, HasDerivAt U (U' x) x := by
    rw [uIcc_of_le hab]; intro x hx; exact (hf' x hx).inv (hne x hx)
  have hV : ∀ x ∈ uIcc a b, HasDerivAt V (V' x) x := by
    rw [uIcc_of_le hab]; intro x hx; exact (hasDerivAt_PiK (f x)).comp x (hf x hx)
  have hfc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hf'c : ContinuousOn f' (Icc a b) := fun x hx => (hf' x hx).continuousAt.continuousWithinAt
  have hU'c : ContinuousOn U' (Icc a b) :=
    (hc.neg).div (hf'c.pow 2) (fun x hx => pow_ne_zero 2 (hne x hx))
  have hV'c : ContinuousOn V' (Icc a b) := (kap_continuous.comp_continuousOn hfc).mul hf'c
  have hVc : ContinuousOn V (Icc a b) := PiK_continuous.comp_continuousOn hfc
  have hU'i : IntervalIntegrable U' volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hU'c)
  have hV'i : IntervalIntegrable V' volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hV'c)
  have hparts := integral_mul_deriv_eq_deriv_mul hU hV hU'i hV'i
  have hlhs : ∫ x in a..b, U x * V' x = ∫ x in a..b, kap (f x) := by
    apply integral_congr; rw [uIcc_of_le hab]; intro x hx
    simp only [U, V']; field_simp [hne x hx]
  rw [hlhs] at hparts
  rw [hparts]
  -- bounds on the pieces
  have hUb : ∀ x ∈ Icc a b, 0 < U x ∧ U x ≤ 1 / lam := by
    intro x hx
    have h1 := hpos x hx
    refine ⟨inv_pos.mpr (by linarith), ?_⟩
    simp only [U]; rw [one_div]; exact inv_anti₀ hlam h1
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hPa := abs_PiK_le (f a); have hPb := abs_PiK_le (f b)
  have hUa := hUb a ha; have hUb' := hUb b hb
  -- the integral term
  have hFTC : ∫ x in a..b, U' x = U b - U a := integral_eq_sub_of_hasDerivAt hU hU'i
  have hUVi : IntervalIntegrable (fun x => U' x * V x) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hU'c.mul hVc)
  have hmid : |∫ x in a..b, U' x * V x| ≤ (1 / 48) * |U b - U a| := by
    rcases hsign with hs | hs
    · -- `f'' ≥ 0`, so `U' ≤ 0`
      have hU'n : ∀ x ∈ Icc a b, U' x ≤ 0 := by
        intro x hx; simp only [U']
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hs x hx]) (sq_nonneg _)
      have lo : ∫ x in a..b, U' x * (1 / 48) ≤ ∫ x in a..b, U' x * V x := by
        apply integral_mono_on hab (hU'i.mul_const _) hUVi
        intro x hx; have := abs_le.mp (abs_PiK_le (f x))
        have hv : V x = PiK (f x) := rfl
        rw [hv]; nlinarith [hU'n x hx]
      have hi : ∫ x in a..b, U' x * V x ≤ ∫ x in a..b, -(U' x * (1 / 48)) := by
        apply integral_mono_on hab hUVi (hU'i.mul_const _).neg
        intro x hx; have := abs_le.mp (abs_PiK_le (f x))
        have hv : V x = PiK (f x) := rfl
        simp only [Pi.neg_apply]
        rw [hv]; nlinarith [hU'n x hx]
      rw [intervalIntegral.integral_mul_const, hFTC] at lo
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, hFTC] at hi
      rw [abs_le]; constructor <;> cases abs_cases (U b - U a) <;> nlinarith
    · have hU'n : ∀ x ∈ Icc a b, 0 ≤ U' x := by
        intro x hx; simp only [U']
        exact div_nonneg (by linarith [hs x hx]) (sq_nonneg _)
      have lo : ∫ x in a..b, -(U' x * (1 / 48)) ≤ ∫ x in a..b, U' x * V x := by
        apply integral_mono_on hab (hU'i.mul_const _).neg hUVi
        intro x hx; have := abs_le.mp (abs_PiK_le (f x))
        have hv : V x = PiK (f x) := rfl
        simp only [Pi.neg_apply]
        rw [hv]; nlinarith [hU'n x hx]
      have hi : ∫ x in a..b, U' x * V x ≤ ∫ x in a..b, U' x * (1 / 48) := by
        apply integral_mono_on hab hUVi (hU'i.mul_const _)
        intro x hx; have := abs_le.mp (abs_PiK_le (f x))
        have hv : V x = PiK (f x) := rfl
        rw [hv]; nlinarith [hU'n x hx]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, hFTC] at lo
      rw [intervalIntegral.integral_mul_const, hFTC] at hi
      rw [abs_le]; constructor <;> cases abs_cases (U b - U a) <;> nlinarith
  have hdiff : |U b - U a| ≤ 1 / lam := by
    rw [abs_le]; constructor <;> linarith [hUa.1, hUa.2, hUb'.1, hUb'.2]
  have e1 : |U b * V b| ≤ (1 / lam) * (1 / 48) := by
    rw [abs_mul, abs_of_pos hUb'.1]
    exact mul_le_mul hUb'.2 hPb (abs_nonneg _) (by positivity)
  have e2 : |U a * V a| ≤ (1 / lam) * (1 / 48) := by
    rw [abs_mul, abs_of_pos hUa.1]
    exact mul_le_mul hUa.2 hPa (abs_nonneg _) (by positivity)
  have : 1 / (16 * lam) = (1 / lam) * (1 / 48) + (1 / lam) * (1 / 48) + (1 / 48) * (1 / lam) := by
    field_simp; ring
  rw [this]
  calc |U b * V b - U a * V a - ∫ x in a..b, U' x * V x|
      ≤ |U b * V b| + |U a * V a| + |∫ x in a..b, U' x * V x| := by
        have h1 := abs_sub (U b * V b - U a * V a) (∫ x in a..b, U' x * V x)
        have h2 := abs_sub (U b * V b) (U a * V a)
        linarith
    _ ≤ _ := by gcongr; linarith [mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 1 / 48)]

/-- First-derivative test with `|f'| ≥ λ` of either sign. -/
theorem vdc1_abs {f f' f'' : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hc : ContinuousOn f'' (Icc a b))
    (hbig : (∀ x ∈ Icc a b, lam ≤ f' x) ∨ (∀ x ∈ Icc a b, f' x ≤ -lam))
    (hsign : (∀ x ∈ Icc a b, 0 ≤ f'' x) ∨ (∀ x ∈ Icc a b, f'' x ≤ 0)) :
    |∫ x in a..b, kap (f x)| ≤ 1 / (16 * lam) := by
  rcases hbig with h | h
  · exact vdc1 hab hlam hf hf' hc h hsign
  · have e : ∫ x in a..b, kap (f x) = ∫ x in a..b, kap ((fun y => -f y) x) := by
      apply integral_congr; intro x _; simp only [kap_neg]
    rw [e]
    refine vdc1 (f' := fun x => -f' x) (f'' := fun x => -f'' x) hab hlam
      (fun x hx => (hf x hx).neg) (fun x hx => (hf' x hx).neg) hc.neg
      (fun x hx => by linarith [h x hx]) ?_
    rcases hsign with hs | hs
    · exact Or.inr (fun x hx => by linarith [hs x hx])
    · exact Or.inl (fun x hx => by linarith [hs x hx])

/-- Splitting at an arbitrary point `c`. -/
lemma split_at {g : ℝ → ℝ} {a b c B1 B2 : ℝ} (hab : a ≤ b) (hint : IntervalIntegrable g volume a b)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (h1 : ∀ b' ∈ Icc a b, b' ≤ c → |∫ x in a..b', g x| ≤ B1)
    (h2 : ∀ a' ∈ Icc a b, c ≤ a' → |∫ x in a'..b, g x| ≤ B2) :
    |∫ x in a..b, g x| ≤ B1 + B2 := by
  rcases le_or_gt c a with hca | hca
  · have := h2 a ⟨le_rfl, hab⟩ hca; linarith
  rcases le_or_gt b c with hbc | hbc
  · have := h1 b ⟨hab, le_rfl⟩ hbc; linarith
  have hi1 : IntervalIntegrable g volume a c := hint.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le hca.le]; exact Icc_subset_Icc le_rfl hbc.le)
  have hi2 : IntervalIntegrable g volume c b := hint.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le hbc.le]; exact Icc_subset_Icc hca.le le_rfl)
  rw [← integral_add_adjacent_intervals hi1 hi2]
  have := h1 c ⟨hca.le, hbc.le⟩ le_rfl
  have := h2 c ⟨hca.le, hbc.le⟩ le_rfl
  calc _ ≤ |∫ x in a..c, g x| + |∫ x in c..b, g x| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- A bound on all compact sub-intervals `[a', b'] ⊂ (a, b)` extends to `[a, b]`, for integrands
bounded by `1/12` (such as `κ ∘ f`). -/
lemma bound_of_interior {g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hint : IntervalIntegrable g volume a b) (hg : ∀ x, |g x| ≤ 1 / 12)
    (h : ∀ a' b', a < a' → a' ≤ b' → b' < b → |∫ x in a'..b', g x| ≤ C) :
    |∫ x in a..b, g x| ≤ C := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst heq
    simp only [integral_same, abs_zero]; exact hC
  · apply le_of_forall_pos_lt_add
    intro ε hε
    set η := min (ε * 3) ((b - a) / 4) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have hη1 : η ≤ ε * 3 := min_le_left _ _
    have hη2 : η ≤ (b - a) / 4 := min_le_right _ _
    have hsub : ∀ c d, a ≤ c → c ≤ d → d ≤ b → IntervalIntegrable g volume c d := by
      intro c d h1 h2 h3
      exact hint.mono_set (by rw [uIcc_of_le hab, uIcc_of_le h2]; exact Icc_subset_Icc h1 h3)
    have hsplit : ∫ x in a..b, g x =
        (∫ x in a..(a + η), g x) + (∫ x in (a + η)..(b - η), g x) + ∫ x in (b - η)..b, g x := by
      rw [integral_add_adjacent_intervals (hsub _ _ le_rfl (by linarith) (by linarith))
          (hsub _ _ (by linarith) (by linarith) (by linarith)),
        integral_add_adjacent_intervals (hsub _ _ le_rfl (by linarith) (by linarith))
          (hsub _ _ (by linarith) (by linarith) le_rfl)]
    have hedge : ∀ c d, c ≤ d → d - c ≤ η → |∫ x in c..d, g x| ≤ η / 12 := by
      intro c d hcd hdc
      have := norm_integral_le_of_norm_le_const (a := c) (b := d) (C := 1 / 12) (f := g)
        (fun x _ => by rw [Real.norm_eq_abs]; exact hg x)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ d - c)] at this
      nlinarith
    have hm := h (a + η) (b - η) (by linarith) (by linarith) (by linarith)
    have he1 := hedge a (a + η) (by linarith) (by linarith)
    have he2 := hedge (b - η) b (by linarith) (by linarith)
    rw [hsplit]
    calc _ ≤ |∫ x in a..(a + η), g x| + |∫ x in (a + η)..(b - η), g x| + |∫ x in (b - η)..b, g x| := by
          have := abs_add_le ((∫ x in a..(a + η), g x) + ∫ x in (a + η)..(b - η), g x)
            (∫ x in (b - η)..b, g x)
          have := abs_add_le (∫ x in a..(a + η), g x) (∫ x in (a + η)..(b - η), g x)
          linarith
      _ < C + ε := by linarith

end

end TorquatoStillinger
