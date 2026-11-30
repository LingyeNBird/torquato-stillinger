module

public import TorquatoStillinger.Pisot.FibTwoSided

@[expose] public section


/-!
# Fibonacci: logarithmic second-order discrepancy

For the Fibonacci laminate the windows of `S - S̄` satisfy
`|Σ_{i<ℓ} (S(n₀+i) - S̄)| ≤ A (J+1)` whenever `ℓ ≤ |σ^J(b)|`, hence `≤ A' (1 + log ℓ)`.

Each level-`k` supertile starts at a height where `|S| ≲ r^k` and has length `≲ φ^k`, with
`r φ = 1`. A prefix of a level-`k` supertile is one full level-`(k-1)` supertile (bounded
contribution) plus a prefix of a level-`(k-1)` supertile, so prefix sums grow linearly in `k`.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

lemma rF_sq_add : rF ^ 2 + rF = 1 := by
  unfold rF; have := s5_sq; nlinarith

lemma fl_zero (x : Bool) : fl 0 x = 1 := by simp [fl, fsubN]

lemma fl_upper (k : ℕ) : (fl k false : ℝ) * rF ^ (k + 1) ≤ 1 ∧ (fl k true : ℝ) * rF ^ k ≤ 1 := by
  have hr := rF_bounds; have h2 := rF_sq_add
  induction k with
  | zero => simp [fl_zero]; linarith
  | succ k ih =>
    rw [fl_succ_false, fl_succ_true]; push_cast
    constructor
    · have e : ((fl k false : ℝ) + fl k true) * rF ^ (k + 1 + 1) =
          (fl k false * rF ^ (k + 1)) * rF + (fl k true * rF ^ k) * rF ^ 2 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right ih.1 rF_pos.le
      have := mul_le_mul_of_nonneg_right ih.2 (sq_nonneg rF)
      nlinarith
    · exact ih.1

lemma fl_lower (k : ℕ) : 1 ≤ (fl k false : ℝ) * rF ^ k ∧ rF ≤ (fl k true : ℝ) * rF ^ k := by
  have hr := rF_bounds; have h2 := rF_sq_add
  induction k with
  | zero => simp [fl_zero]; linarith
  | succ k ih =>
    rw [fl_succ_false, fl_succ_true]; push_cast
    constructor
    · have e : ((fl k false : ℝ) + fl k true) * rF ^ (k + 1) =
          (fl k false * rF ^ k) * rF + (fl k true * rF ^ k) * rF := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right ih.1 rF_pos.le
      have := mul_le_mul_of_nonneg_right ih.2 rF_pos.le
      nlinarith
    · have e : (fl k false : ℝ) * rF ^ (k + 1) = (fl k false * rF ^ k) * rF := by ring
      rw [e]; have := mul_le_mul_of_nonneg_right ih.1 rF_pos.le; linarith

/-! ### Prefix sums inside a supertile -/

/-- Coefficient of the supertile-mean convergence. -/
def KqF : ℝ := KdF / (1 - rF) + KdF
/-- Offset constant. -/
def C1F : ℝ := 2 * PF + BpreF

/-- Per-level constant. -/
def BF (Sbar : ℝ) : ℝ := (C1F + KqF) / rF + C1F + |Sbar|

lemma C1F_rec : PF ≤ C1F * (1 - rF) := by
  have hr := rF_bounds
  have hne : (1 : ℝ) - rF ≠ 0 := by linarith [hr.2]
  have e : BpreF * (1 - rF) = PF := by unfold BpreF; field_simp
  unfold C1F
  have := PF_nonneg
  nlinarith

section pre
variable (Sbar : ℝ) (hq : ∀ j x, |qF j x - Sbar| ≤ KqF * rF ^ j)
include hq

theorem pre_bound : ∀ (k : ℕ) (x : Bool) (c : ℝ), |c| ≤ C1F * rF ^ k → ∀ p ≤ fl k x,
    |∑ i ∈ range p, (c + Spre (fsubN k [x]) i - Sbar)| ≤ BF Sbar * (k + 1) := by
  have hr := rF_bounds
  have hC1 : 0 ≤ C1F := by unfold C1F; have := PF_nonneg; have := BpreF_nonneg; positivity
  have hKq : 0 ≤ KqF := by unfold KqF; have := KdF_nonneg; have : 0 < 1 - rF := by linarith
                           positivity
  have hB1 : (C1F + KqF) / rF ≤ BF Sbar := by unfold BF; have := abs_nonneg Sbar; linarith
  have hB2 : C1F + |Sbar| ≤ BF Sbar := by
    unfold BF; have : 0 ≤ (C1F + KqF) / rF := div_nonneg (by linarith) rF_pos.le; linarith
  have hB0 : 0 ≤ BF Sbar := le_trans (by positivity) hB2
  intro k
  induction k with
  | zero =>
    intro x c hc p hp
    rw [fl_zero] at hp
    simp only [pow_zero, mul_one] at hc
    interval_cases p
    · simp; positivity
    · simp only [range_one, sum_singleton, Nat.cast_zero, zero_add, one_mul]
      have : Spre (fsubN 0 [x]) 0 = 0 := by simp [Spre, wsum]
      rw [this, add_zero]
      have := abs_sub c Sbar; linarith
  | succ k ih =>
    intro x c hc p hp
    have hrk : rF ^ (k + 1) ≤ rF ^ k := pow_le_pow_of_le_one rF_pos.le hr.2.le (by omega)
    have hck : |c| ≤ C1F * rF ^ k := le_trans hc (mul_le_mul_of_nonneg_left hrk hC1)
    have hmono : BF Sbar * ((k : ℝ) + 1) ≤ BF Sbar * (((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast; nlinarith
    cases x
    · -- `σ^{k+1}(a) = σ^k(a) σ^k(b)`
      rw [fsubN_succ_false]
      rw [fl_succ_false] at hp
      set A := fsubN k [false]
      have hAl : A.length = fl k false := rfl
      rcases le_or_gt p (fl k false) with h | h
      · have e : ∑ i ∈ range p, (c + Spre (A ++ fsubN k [true]) i - Sbar) =
            ∑ i ∈ range p, (c + Spre A i - Sbar) := by
          apply sum_congr rfl; intro i hi; rw [Spre_append_left _ _ _ (by rw [hAl]; have := mem_range.mp hi; omega)]
        rw [e]; exact le_trans (ih false c hck p h) hmono
      · obtain ⟨p', rfl⟩ : ∃ p', p = fl k false + p' := ⟨p - fl k false, by omega⟩
        rw [sum_range_add]
        have e1 : ∑ i ∈ range (fl k false), (c + Spre (A ++ fsubN k [true]) i - Sbar) =
            fl k false * (c + qF k false - Sbar) := by
          rw [← tile_sum Sbar k false c]
          apply sum_congr rfl; intro i hi
          rw [Spre_append_left _ _ _ (by rw [hAl]; exact (mem_range.mp hi).le)]
        have hwA : wsum psF A = lF ^ k * psF false := by
          simp only [A]; rw [wsum_fsubN]; simp [wsum]
        have e2 : ∑ i ∈ range p', (c + Spre (A ++ fsubN k [true]) (fl k false + i) - Sbar) =
            ∑ i ∈ range p', ((c + lF ^ k * psF false) + Spre (fsubN k [true]) i - Sbar) := by
          apply sum_congr rfl; intro i _
          rw [← hAl, Spre_append_right, hwA]; ring
        rw [e1, e2]
        -- the full subtile
        have t1 : |(fl k false : ℝ) * (c + qF k false - Sbar)| ≤ (C1F + KqF) / rF := by
          have hfl := (fl_upper k).1
          have hq' := hq k false
          have h0 : (0 : ℝ) ≤ fl k false := Nat.cast_nonneg _
          rw [abs_mul, abs_of_nonneg h0]
          have : |c + qF k false - Sbar| ≤ (C1F + KqF) * rF ^ k := by
            have := abs_add_le c (qF k false - Sbar)
            rw [show c + qF k false - Sbar = c + (qF k false - Sbar) by ring]
            nlinarith
          have hfr : (fl k false : ℝ) * rF ^ k ≤ 1 / rF := by
            rw [le_div_iff₀ rF_pos]; calc _ = (fl k false : ℝ) * rF ^ (k + 1) := by ring
              _ ≤ 1 := hfl
          calc (fl k false : ℝ) * |c + qF k false - Sbar| ≤ fl k false * ((C1F + KqF) * rF ^ k) :=
                mul_le_mul_of_nonneg_left this h0
            _ = (C1F + KqF) * ((fl k false : ℝ) * rF ^ k) := by ring
            _ ≤ (C1F + KqF) * (1 / rF) := mul_le_mul_of_nonneg_left hfr (by linarith)
            _ = _ := by ring
        -- the partial `b`-subtile
        have hc' : |c + lF ^ k * psF false| ≤ C1F * rF ^ k := by
          have h1 : |lF ^ k * psF false| ≤ rF ^ k * PF := by
            rw [abs_mul, abs_pow, abs_lF]
            exact mul_le_mul_of_nonneg_left (abs_psF_le false) (pow_nonneg rF_pos.le k)
          have h2 := C1F_rec
          have h3 : C1F * rF ^ (k + 1) + rF ^ k * PF ≤ C1F * rF ^ k := by
            have : rF ^ k * PF ≤ rF ^ k * (C1F * (1 - rF)) :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg rF_pos.le k)
            have e : rF ^ k * (C1F * (1 - rF)) = C1F * rF ^ k - C1F * rF ^ (k + 1) := by ring
            linarith
          have := abs_add_le c (lF ^ k * psF false)
          linarith
        have t2 := ih true (c + lF ^ k * psF false) hc' p' (by omega)
        have := abs_add_le ((fl k false : ℝ) * (c + qF k false - Sbar))
          (∑ i ∈ range p', ((c + lF ^ k * psF false) + Spre (fsubN k [true]) i - Sbar))
        push_cast
        nlinarith
    · -- `σ^{k+1}(b) = σ^k(a)`
      rw [fsubN_succ_true]
      rw [fl_succ_true] at hp
      exact le_trans (ih false c hck p hp) hmono

/-! ### Windows of length at most one minimal supertile -/

theorem window_tiles (J : ℕ) : ∀ (Y : List Bool) (c : ℝ),
    (∀ m ≤ Y.length, |c + lF ^ J * wsum psF (Y.take m)| ≤ C1F * rF ^ J) →
    ∀ p ℓ, p + ℓ ≤ (fsubN J Y).length → ℓ ≤ fl J true →
    |∑ i ∈ range ℓ, (c + Spre (fsubN J Y) (p + i) - Sbar)| ≤ 3 * (BF Sbar * (J + 1)) := by
  have hB0 : 0 ≤ BF Sbar := by
    unfold BF; have := rF_pos
    have : 0 ≤ C1F := by unfold C1F; have := PF_nonneg; have := BpreF_nonneg; positivity
    have : 0 ≤ KqF := by unfold KqF; have := KdF_nonneg; have : 0 < 1 - rF := by linarith [rF_bounds.2]
                         positivity
    positivity
  intro Y
  induction Y with
  | nil =>
    intro c _ p ℓ hl _
    rw [fsubN_nil] at hl; simp at hl
    rw [hl.2]; simp; positivity
  | cons y Y ih =>
    intro c hY p ℓ hl hℓ
    have hc0 : |c| ≤ C1F * rF ^ J := by have := hY 0 (Nat.zero_le _); simpa [wsum] using this
    rw [fsubN_cons] at hl ⊢
    set A := fsubN J [y]
    have hAl : A.length = fl J y := rfl
    have hwA : wsum psF A = lF ^ J * psF y := by simp only [A]; rw [wsum_fsubN]; simp [wsum]
    have hY' : ∀ m ≤ Y.length, |(c + lF ^ J * psF y) + lF ^ J * wsum psF (Y.take m)| ≤ C1F * rF ^ J := by
      intro m hm
      have := hY (m + 1) (by simp; omega)
      rw [List.take_succ_cons] at this
      have e : wsum psF (y :: Y.take m) = psF y + wsum psF (Y.take m) := by simp [wsum]
      rw [e] at this
      convert this using 2; ring
    rw [List.length_append] at hl
    rcases le_or_gt A.length p with hp | hp
    · -- window inside `σ^J(Y)`
      obtain ⟨p', rfl⟩ : ∃ p', p = A.length + p' := ⟨p - A.length, by omega⟩
      have e : ∑ i ∈ range ℓ, (c + Spre (A ++ fsubN J Y) (A.length + p' + i) - Sbar) =
          ∑ i ∈ range ℓ, ((c + lF ^ J * psF y) + Spre (fsubN J Y) (p' + i) - Sbar) := by
        apply sum_congr rfl; intro i _
        rw [add_assoc, Spre_append_right, hwA]; ring
      rw [e]; exact ih _ hY' p' ℓ (by omega) hℓ
    · -- window starts in the first tile
      have hpre := pre_bound Sbar hq J y c hc0
      set f : ℕ → ℝ := fun i => c + Spre A i - Sbar
      rcases le_or_gt (p + ℓ) A.length with h2 | h2
      · have e : ∑ i ∈ range ℓ, (c + Spre (A ++ fsubN J Y) (p + i) - Sbar) =
            ∑ i ∈ range (p + ℓ), f i - ∑ i ∈ range p, f i := by
          rw [sum_range_add, add_sub_cancel_left]
          apply sum_congr rfl; intro i hi
          simp only [f]; rw [Spre_append_left _ _ _ (by have := mem_range.mp hi; omega)]
        rw [e]
        have a1 := hpre (p + ℓ) (by rw [← hAl]; exact h2)
        have a2 := hpre p (by rw [← hAl]; omega)
        have := abs_sub (∑ i ∈ range (p + ℓ), f i) (∑ i ∈ range p, f i)
        simp only [f] at *
        nlinarith
      · obtain ⟨ℓ2, hℓ2⟩ : ∃ ℓ2, ℓ = (A.length - p) + ℓ2 := ⟨ℓ - (A.length - p), by omega⟩
        rw [hℓ2, sum_range_add]
        have e1 : ∑ i ∈ range (A.length - p), (c + Spre (A ++ fsubN J Y) (p + i) - Sbar) =
            ∑ i ∈ range A.length, f i - ∑ i ∈ range p, f i := by
          rw [show A.length = p + (A.length - p) by omega, sum_range_add, add_sub_cancel_left]
          rw [show p + (A.length - p) - p = A.length - p by omega]
          apply sum_congr rfl; intro i hi
          simp only [f]; rw [Spre_append_left _ _ _ (by have := mem_range.mp hi; omega)]
        have e2 : ∑ i ∈ range ℓ2, (c + Spre (A ++ fsubN J Y) (p + (A.length - p + i)) - Sbar) =
            ∑ i ∈ range ℓ2, ((c + lF ^ J * psF y) + Spre (fsubN J Y) i - Sbar) := by
          apply sum_congr rfl; intro i _
          rw [show p + (A.length - p + i) = A.length + i by omega, Spre_append_right, hwA]; ring
        rw [e1, e2]
        -- the second part is a prefix of the first tile of `σ^J(Y)`
        cases Y with
        | nil => rw [fsubN_nil] at hl; simp at hl; omega
        | cons y2 Y2 =>
          have hc2 : |c + lF ^ J * psF y| ≤ C1F * rF ^ J := by
            have := hY' 0 (Nat.zero_le _); simpa [wsum] using this
          have hfl2 : ℓ2 ≤ fl J y2 := by
            have : fl J true ≤ fl J y2 := by cases y2; exact fl_true_le J; exact le_rfl
            omega
          have e3 : ∑ i ∈ range ℓ2, ((c + lF ^ J * psF y) + Spre (fsubN J (y2 :: Y2)) i - Sbar) =
              ∑ i ∈ range ℓ2, ((c + lF ^ J * psF y) + Spre (fsubN J [y2]) i - Sbar) := by
            apply sum_congr rfl; intro i hi
            rw [fsubN_cons, Spre_append_left _ _ _ (by
              show i ≤ fl J y2; have := mem_range.mp hi; omega)]
          rw [e3]
          have b3 := pre_bound Sbar hq J y2 _ hc2 ℓ2 hfl2
          have a1 := hpre A.length (by rw [hAl])
          have a2 := hpre p (by rw [← hAl]; omega)
          have := abs_sub (∑ i ∈ range A.length, f i) (∑ i ∈ range p, f i)
          have := abs_add_le (∑ i ∈ range A.length, f i - ∑ i ∈ range p, f i)
            (∑ i ∈ range ℓ2, ((c + lF ^ J * psF y) + Spre (fsubN J [y2]) i - Sbar))
          simp only [f] at *
          nlinarith

end pre

/-! ### The two-sided Fibonacci sequence -/

theorem SF_window_level : ∃ Sbar : ℝ, (∀ j x, |qF j x - Sbar| ≤ KqF * rF ^ j) ∧
    ∀ (n0 : ℤ) (ℓ J : ℕ), ℓ ≤ fl J true →
      |∑ i ∈ range ℓ, (SF (n0 + i) - Sbar)| ≤ 3 * (BF Sbar * (J + 1)) := by
  obtain ⟨Sbar, hlim⟩ := qF_limit
  have hq : ∀ j x, |qF j x - Sbar| ≤ KqF * rF ^ j := fun j x => by unfold KqF; exact hlim j x
  refine ⟨Sbar, hq, fun n0 ℓ J hℓ => ?_⟩
  have hr := rF_bounds
  set K := J + n0.natAbs + ℓ + 1
  have hK2 : J ≤ 2 * K := by omega
  have ht := fl_true_ge (2 * K); have hf := fl_false_ge (2 * K)
  set c := fl (2 * K) true
  have hread : ∀ i ∈ range ℓ, SF (n0 + i) - Sbar =
      -(lF ^ (2 * K) * psF true) + Spre (WKF K) ((n0 + c).toNat + i) - Sbar := by
    intro i hi; rw [mem_range] at hi
    rw [SF_read K _ (by omega) (by omega), show (n0 + ↑i + ↑c).toNat = (n0 + c).toNat + i by omega]
  rw [sum_congr rfl hread]
  have hW : WKF K = fsubN J (fsubN (2 * K - J) [true, false]) := by
    unfold WKF; rw [← fsubN_add]; congr 1; omega
  rw [hW]
  have hrj : 0 ≤ rF ^ J := pow_nonneg rF_pos.le J
  have hYc : ∀ k ≤ (fsubN (2 * K - J) [true, false]).length,
      |-(lF ^ (2 * K) * psF true) + lF ^ J * wsum psF ((fsubN (2 * K - J) [true, false]).take k)| ≤
        C1F * rF ^ J := by
    intro k hk
    have h1 := Spre_pair_bound (2 * K - J) k hk
    unfold Spre at h1
    have h2 : |lF ^ (2 * K) * psF true| ≤ rF ^ J * PF := by
      rw [abs_mul, abs_pow, abs_lF]
      have : rF ^ (2 * K) ≤ rF ^ J := pow_le_pow_of_le_one rF_pos.le hr.2.le hK2
      nlinarith [abs_psF_le true, abs_nonneg (psF true), pow_nonneg rF_pos.le (2 * K)]
    have h3 : |lF ^ J * wsum psF ((fsubN (2 * K - J) [true, false]).take k)| ≤ rF ^ J * (PF + BpreF) := by
      rw [abs_mul, abs_pow, abs_lF]; exact mul_le_mul_of_nonneg_left h1 hrj
    calc _ ≤ |-(lF ^ (2 * K) * psF true)| +
          |lF ^ J * wsum psF ((fsubN (2 * K - J) [true, false]).take k)| := abs_add_le _ _
      _ ≤ rF ^ J * PF + rF ^ J * (PF + BpreF) := by rw [abs_neg]; linarith
      _ = C1F * rF ^ J := by unfold C1F; ring
  have hlen : (n0 + c).toNat + ℓ ≤ (fsubN J (fsubN (2 * K - J) [true, false])).length := by
    rw [← hW, WKF_length]; omega
  exact window_tiles Sbar hq J _ _ hYc _ ℓ hlen hℓ

/-- Levels needed for windows of length `ℓ`: `J + 1 ≤ 3 + 3 log ℓ`. -/
lemma level_of_length (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ J : ℕ, ℓ ≤ fl J true ∧ (J : ℝ) + 1 ≤ 3 + 3 * Real.log ℓ := by
  classical
  have hex : ∃ J, ℓ ≤ fl J true := ⟨ℓ, fl_true_ge ℓ⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  set J := Nat.find hex
  have hlog0 : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast hℓ)
  rcases Nat.eq_zero_or_pos J with h0 | hpos
  · rw [h0]; push_cast; linarith
  · have hlt : fl (J - 1) true < ℓ := by
      have := Nat.find_min hex (show J - 1 < J by omega); omega
    have hlow := (fl_lower (J - 1)).2
    have hr := rF_bounds
    have hrlt : rF < 62 / 100 := by unfold rF; linarith [s5_bounds.2]
    have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    have hrJ : 0 < rF ^ (J - 1) := pow_pos rF_pos _
    have h1 : rF < (ℓ : ℝ) * rF ^ (J - 1) := by
      have : (fl (J - 1) true : ℝ) < ℓ := by exact_mod_cast hlt
      nlinarith
    have h2 := Real.log_lt_log rF_pos h1
    rw [Real.log_mul hℓr.ne' hrJ.ne', Real.log_pow] at h2
    -- `u = -log rF ≥ 1 - rF ≥ 0.38`
    have hu : 38 / 100 ≤ -Real.log rF := by
      have := Real.one_sub_inv_le_log_of_pos (show 0 < rF⁻¹ from inv_pos.mpr rF_pos)
      rw [Real.log_inv, inv_inv] at this
      linarith
    have hJ1 : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by rw [Nat.cast_sub hpos]; simp
    rw [hJ1] at h2
    -- `(J - 2) u < log ℓ`
    have h3 : ((J : ℝ) - 2) * (-Real.log rF) < Real.log ℓ := by nlinarith
    by_cases hJ2 : (J : ℝ) ≤ 2
    · linarith
    · push_neg at hJ2
      have : ((J : ℝ) - 2) * (38 / 100) ≤ ((J : ℝ) - 2) * (-Real.log rF) :=
        mul_le_mul_of_nonneg_left hu (by linarith)
      nlinarith

/-- **Fibonacci: logarithmic second-order discrepancy.** -/
theorem SF_window_log : ∃ Sbar : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ (n0 : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
    |∑ i ∈ range ℓ, (SF (n0 + i) - Sbar)| ≤ A * (1 + Real.log ℓ) := by
  obtain ⟨Sbar, hq, hw⟩ := SF_window_level
  have hB0 : 0 ≤ BF Sbar := by
    unfold BF; have := rF_pos
    have : 0 ≤ C1F := by unfold C1F; have := PF_nonneg; have := BpreF_nonneg; positivity
    have : 0 ≤ KqF := by unfold KqF; have := KdF_nonneg; have : 0 < 1 - rF := by linarith [rF_bounds.2]
                         positivity
    positivity
  refine ⟨Sbar, 9 * BF Sbar, by positivity, fun n0 ℓ hℓ => ?_⟩
  obtain ⟨J, hJ, hJl⟩ := level_of_length ℓ hℓ
  refine le_trans (hw n0 ℓ J hJ) ?_
  nlinarith

end

end TorquatoStillinger
