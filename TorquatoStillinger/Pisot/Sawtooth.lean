module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section


/-!
# Sawtooth, its correlation `κ`, and the periodic antiderivative `Π`

* `saw t = {t} - 1/2`;
* `kap t = B̃₂({t})/2 = ({t}² - {t} + 1/6)/2`, continuous, even, `|kap| ≤ 1/12`;
* `PiK t = B̃₃({t})/6`, **differentiable everywhere** with `PiK' = kap`, `|PiK| ≤ 1/48`;
* `∫₀¹ saw(u + p) saw(u + q) du = kap (p - q)`;
* exact lattice count: `⌊u + w⌋ - ⌈u - w⌉ + 1 = 2w - saw(u + w) + saw(u - w)` if `u - w ∉ ℤ`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory intervalIntegral Set Filter Topology

/-- Sawtooth `s(t) = {t} - 1/2`. -/
def saw (t : ℝ) : ℝ := Int.fract t - 1 / 2

/-- `B₂(u)/2`. -/
def bp2 (u : ℝ) : ℝ := (u ^ 2 - u + 1 / 6) / 2

/-- `B₃(u)/6`, an antiderivative of `bp2`. -/
def bp3 (u : ℝ) : ℝ := (u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u) / 6

/-- Sawtooth correlation `κ(t) = B̃₂(t)/2`. -/
def kap (t : ℝ) : ℝ := bp2 (Int.fract t)

/-- Periodic antiderivative of `κ`. -/
def PiK (t : ℝ) : ℝ := bp3 (Int.fract t)

lemma hasDerivAt_bp3 (u : ℝ) : HasDerivAt bp3 (bp2 u) u := by
  have h := ((((hasDerivAt_pow 3 u).sub ((hasDerivAt_pow 2 u).const_mul (3 / 2))).add
    ((hasDerivAt_id u).const_mul (1 / 2))).div_const 6)
  convert h using 1
  · funext x; simp [bp3]
  · simp [bp2]; ring

lemma bp2_one : bp2 1 = bp2 0 := by norm_num [bp2]
lemma bp3_one : bp3 1 = bp3 0 := by norm_num [bp3]

lemma kap_continuous : Continuous kap := by
  have := ContinuousOn.comp_fract (s := id) (f := fun (_ : ℝ) (u : ℝ) => bp2 u)
    (by unfold bp2; exact (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2 ^ 2 - p.2 + 1 / 6) / 2).continuousOn)
    continuous_id (fun _ => bp2_one.symm)
  exact this

lemma PiK_continuous : Continuous PiK := by
  have := ContinuousOn.comp_fract (s := id) (f := fun (_ : ℝ) (u : ℝ) => bp3 u)
    (by unfold bp3
        exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
          (p.2 ^ 3 - 3 / 2 * p.2 ^ 2 + 1 / 2 * p.2) / 6).continuousOn)
    continuous_id (fun _ => bp3_one.symm)
  exact this

lemma fract_eq_sub_of_mem_Ico {n : ℤ} {x : ℝ} (h : x ∈ Ico (n : ℝ) (n + 1)) : Int.fract x = x - n :=
  Int.fract_eq_iff.mpr ⟨by linarith [h.1], by linarith [h.2], ⟨n, by ring⟩⟩

/-- On `(m, m+1]` the periodic functions are the polynomials shifted by `m`. -/
lemma PiK_kap_of_mem_Ioc {m : ℤ} {x : ℝ} (h : x ∈ Ioc (m : ℝ) (m + 1)) :
    PiK x = bp3 (x - m) ∧ kap x = bp2 (x - m) := by
  rcases lt_or_eq_of_le h.2 with h2 | h2
  · have := fract_eq_sub_of_mem_Ico (n := m) ⟨le_of_lt h.1, h2⟩
    exact ⟨by rw [PiK, this], by rw [kap, this]⟩
  · have hf : Int.fract x = 0 := by
      rw [h2]; exact_mod_cast Int.fract_intCast (m + 1)
    have hx : x - m = 1 := by rw [h2]; ring
    exact ⟨by rw [PiK, hf, hx, bp3_one], by rw [kap, hf, hx, bp2_one]⟩

lemma hasDerivAt_PiK (t : ℝ) : HasDerivAt PiK (kap t) t := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := t)]
  apply HasDerivWithinAt.union
  · -- left side: `(m, m+1]` with `m = ⌈t⌉ - 1`
    set m : ℤ := ⌈t⌉ - 1
    have hm1 : (m : ℝ) < t := by
      have := Int.ceil_lt_add_one t; simp only [m]; push_cast; linarith
    have hm2 : t ≤ (m : ℝ) + 1 := by simp only [m]; push_cast; linarith [Int.le_ceil t]
    have hd : HasDerivAt (fun x => bp3 (x - m)) (bp2 (t - m)) t :=
      HasDerivAt.comp_sub_const t (m : ℝ) (hasDerivAt_bp3 _)
    rw [(PiK_kap_of_mem_Ioc (m := m) ⟨hm1, hm2⟩).2]
    refine (hd.hasDerivWithinAt).congr_of_eventuallyEq ?_ (PiK_kap_of_mem_Ioc ⟨hm1, hm2⟩).1
    filter_upwards [Ioc_mem_nhdsLE hm1] with x hx
    exact (PiK_kap_of_mem_Ioc ⟨hx.1, le_trans hx.2 hm2⟩).1
  · -- right side: `[n, n+1)` with `n = ⌊t⌋`
    set n : ℤ := ⌊t⌋
    have hn1 : (n : ℝ) ≤ t := Int.floor_le t
    have hn2 : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
    have hd : HasDerivAt (fun x => bp3 (x - n)) (bp2 (t - n)) t :=
      HasDerivAt.comp_sub_const t (n : ℝ) (hasDerivAt_bp3 _)
    have ht : Int.fract t = t - n := fract_eq_sub_of_mem_Ico ⟨hn1, hn2⟩
    rw [show kap t = bp2 (t - n) by rw [kap, ht]]
    refine (hd.hasDerivWithinAt).congr_of_eventuallyEq ?_ (by rw [PiK, ht])
    filter_upwards [Ico_mem_nhdsGE hn2] with x hx
    rw [PiK, fract_eq_sub_of_mem_Ico ⟨le_trans hn1 hx.1, hx.2⟩]

lemma fract_mem (t : ℝ) : 0 ≤ Int.fract t ∧ Int.fract t < 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩

lemma abs_PiK_le (t : ℝ) : |PiK t| ≤ 1 / 48 := by
  obtain ⟨h0, h1⟩ := fract_mem t
  set u := Int.fract t
  have hp : 0 ≤ u * (1 - u) := mul_nonneg h0 (by linarith)
  have hp' : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hq : |u - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have e : PiK t = -(u * (1 - u)) * (u - 1 / 2) / 6 := by simp only [PiK, bp3, u]; ring
  rw [e, abs_div, abs_mul, abs_neg, abs_of_nonneg hp, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have := mul_le_mul hp' hq (abs_nonneg _) (by norm_num)
  linarith

lemma abs_kap_le (t : ℝ) : |kap t| ≤ 1 / 12 := by
  obtain ⟨h0, h1⟩ := fract_mem t
  simp only [kap, bp2]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Int.fract t - 1 / 2)]

lemma kap_neg (t : ℝ) : kap (-t) = kap t := by
  by_cases h : Int.fract t = 0
  · simp only [kap, Int.fract_neg_eq_zero.mpr h, h]
  · simp only [kap, Int.fract_neg h, bp2]; ring

lemma kap_add_int (t : ℝ) (k : ℤ) : kap (t + k) = kap t := by simp [kap, Int.fract_add_intCast]

lemma saw_add_int (t : ℝ) (k : ℤ) : saw (t + k) = saw t := by simp [saw, Int.fract_add_intCast]

lemma abs_saw_le (t : ℝ) : |saw t| ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := fract_mem t
  simp only [saw]; rw [abs_le]; constructor <;> linarith

lemma saw_measurable : Measurable saw := by
  unfold saw; exact ((measurable_fract (R := ℝ)).sub_const _)

/-! ### Period correlation of two sawtooths -/

/-- Integral of a quadratic polynomial. -/
lemma integral_quad (a b β γ : ℝ) :
    ∫ v in a..b, (v ^ 2 + β * v + γ) =
      (b ^ 3 - a ^ 3) / 3 + β * (b ^ 2 - a ^ 2) / 2 + γ * (b - a) := by
  have hF : ∀ x ∈ uIcc a b, HasDerivAt (fun v => v ^ 3 / 3 + β * (v ^ 2 / 2) + γ * v)
      (x ^ 2 + β * x + γ) x := by
    intro x _
    have := (((hasDerivAt_pow 3 x).div_const 3).add (((hasDerivAt_pow 2 x).div_const 2).const_mul β)).add
      ((hasDerivAt_id x).const_mul γ)
    convert this using 1
    · funext v; simp only [Pi.add_apply, id]
    · norm_num
  rw [integral_eq_sub_of_hasDerivAt hF (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

lemma ae_ne_real (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := Measure.ae_ne volume c

/-- `∫₀¹ s(v + d) s(v) dv = B₂(d)/2` for `d ∈ [0, 1)`. -/
lemma saw_corr_frac (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ∫ v in (0 : ℝ)..1, saw (v + d) * saw v = bp2 d := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun v => saw (v + d) * saw v) volume a b := by
    intro a b
    refine (intervalIntegrable_iff.mpr ?_)
    refine Measure.integrableOn_of_bounded (M := 1 / 4) ?_ ?_ ?_
    · simp
    · exact ((saw_measurable.comp (measurable_id.add_const d)).mul saw_measurable).aestronglyMeasurable
    · refine Eventually.of_forall (fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := abs_saw_le (v + d); have h2 := abs_saw_le v
      nlinarith [abs_nonneg (saw (v + d)), abs_nonneg (saw v)]
  rw [← integral_add_adjacent_intervals (hint 0 (1 - d)) (hint (1 - d) 1)]
  have e1 : ∫ v in (0 : ℝ)..(1 - d), saw (v + d) * saw v =
      ∫ v in (0 : ℝ)..(1 - d), (v ^ 2 + (d - 1) * v + (d - 1 / 2) * (-1 / 2)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_ne_real (1 - d)] with v hv hmem
    rw [uIoc_of_le (by linarith)] at hmem
    have hv2 : v < 1 - d := lt_of_le_of_ne hmem.2 hv
    have f1 : Int.fract (v + d) = v + d :=
      Int.fract_eq_iff.mpr ⟨by linarith [hmem.1], by linarith, ⟨0, by simp⟩⟩
    have f2 : Int.fract v = v :=
      Int.fract_eq_iff.mpr ⟨by linarith [hmem.1], by linarith, ⟨0, by simp⟩⟩
    simp only [saw, f1, f2]; ring
  have e2 : ∫ v in (1 - d)..1, saw (v + d) * saw v =
      ∫ v in (1 - d)..1, (v ^ 2 + (d - 2) * v + (d - 3 / 2) * (-1 / 2)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_ne_real 1] with v hv hmem
    rw [uIoc_of_le (by linarith)] at hmem
    have hv2 : v < 1 := lt_of_le_of_ne hmem.2 hv
    have f1 : Int.fract (v + d) = v + d - 1 :=
      Int.fract_eq_iff.mpr ⟨by linarith [hmem.1], by linarith, ⟨1, by simp⟩⟩
    have f2 : Int.fract v = v :=
      Int.fract_eq_iff.mpr ⟨by linarith [hmem.1], hv2, ⟨0, by simp⟩⟩
    simp only [saw, f1, f2]; ring
  rw [e1, e2, integral_quad, integral_quad]
  simp only [bp2]; ring

lemma saw_periodic_prod (c : ℝ) : Function.Periodic (fun v => saw (v + c) * saw v) 1 := by
  intro v
  simp only
  rw [show v + 1 + c = (v + c) + ((1 : ℤ) : ℝ) by push_cast; ring,
    show v + 1 = v + ((1 : ℤ) : ℝ) by push_cast; ring, saw_add_int, saw_add_int]

/-- **Correlation formula.** `∫₀¹ s(u + p) s(u + q) du = κ(p - q)`. -/
theorem saw_corr (p q : ℝ) : ∫ u in (0 : ℝ)..1, saw (u + p) * saw (u + q) = kap (p - q) := by
  -- substitute `v = u + q`
  have h1 : ∫ u in (0 : ℝ)..1, saw (u + p) * saw (u + q) =
      ∫ v in q..(q + 1), saw (v + (p - q)) * saw v := by
    have key := intervalIntegral.integral_comp_add_right (a := 0) (b := 1)
      (fun v => saw (v + (p - q)) * saw v) q
    rw [zero_add, add_comm 1 q] at key
    rw [← key]
    apply intervalIntegral.integral_congr; intro u _; simp only; ring_nf
  rw [h1, (saw_periodic_prod (p - q)).intervalIntegral_add_eq q 0, zero_add]
  -- replace `p - q` by its fractional part
  have h2 : ∀ v, saw (v + (p - q)) = saw (v + Int.fract (p - q)) := by
    intro v
    rw [show v + (p - q) = (v + Int.fract (p - q)) + ((⌊p - q⌋ : ℤ) : ℝ) by
      unfold Int.fract; ring, saw_add_int]
  simp_rw [h2]
  rw [saw_corr_frac _ (Int.fract_nonneg _) (Int.fract_lt_one _)]
  rfl

/-! ### Exact lattice count on a row -/

/-- `⌊u + w⌋ - ⌈u - w⌉ + 1 = 2w - s(u + w) + s(u - w)` when `u - w ∉ ℤ`. -/
lemma count_eq_saw (u w : ℝ) (h : Int.fract (u - w) ≠ 0) :
    ((⌊u + w⌋ - ⌈u - w⌉ + 1 : ℤ) : ℝ) = 2 * w - saw (u + w) + saw (u - w) := by
  push_cast
  rw [Int.ceil_eq_add_one_sub_fract h]
  have := Int.self_sub_floor (u + w)
  simp only [saw]
  rw [← Int.self_sub_floor (u + w)]
  ring

end

end TorquatoStillinger
