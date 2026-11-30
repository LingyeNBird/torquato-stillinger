module

public import TorquatoStillinger.Pisot.Reduction
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-!
# The Fibonacci substitution `a ↦ ab, b ↦ a` (Pisot, `λ₂ = (1 - √5)/2`)

* `fsubN j w = σ^j(w)`, lengths, append rules;
* the density `λ_F` making `ψ_F = ψ_{λ_F}` a left `λ₂`-eigenvector:
  `Σ ψ_F over σ^j(x) = λ₂^j ψ_F(x)`;
* **prefix bound**: every prefix of `σ^j(x)` has `|Σ ψ_F| ≤ P/(1 - |λ₂|)`;
* supertile averages `q_j(x)` of the internal partial sums converge geometrically to a common
  limit `S̄` (`|q_j(x) - S̄| ≤ C |λ₂|^j`).
-/

namespace TorquatoStillinger

noncomputable section

open Finset

/-! ### Substitution on words -/

def fsig : Bool → List Bool
  | false => [false, true]
  | true => [false]

def fsub (w : List Bool) : List Bool := w.flatMap fsig

def fsubN : ℕ → List Bool → List Bool
  | 0, w => w
  | j + 1, w => fsubN j (fsub w)

lemma fsub_append (u v : List Bool) : fsub (u ++ v) = fsub u ++ fsub v := by
  unfold fsub; simp [List.flatMap_append]

lemma fsubN_nil (j : ℕ) : fsubN j [] = [] := by
  induction j with
  | zero => rfl
  | succ j ih => simp [fsubN, fsub, ih]

lemma fsubN_append (j : ℕ) (u v : List Bool) : fsubN j (u ++ v) = fsubN j u ++ fsubN j v := by
  induction j generalizing u v with
  | zero => rfl
  | succ j ih => simp only [fsubN, fsub_append, ih]

lemma fsubN_cons (j : ℕ) (x : Bool) (w : List Bool) : fsubN j (x :: w) = fsubN j [x] ++ fsubN j w := by
  rw [← fsubN_append]; rfl

lemma fsubN_add (i j : ℕ) (w : List Bool) : fsubN (i + j) w = fsubN i (fsubN j w) := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, fsubN, ih]; rfl

lemma fsubN_succ' (j : ℕ) (w : List Bool) : fsubN (j + 1) w = fsub (fsubN j w) := by
  rw [show j + 1 = 1 + j by ring, fsubN_add]; rfl

lemma fsubN_succ_single (j : ℕ) (x : Bool) : fsubN (j + 1) [x] = fsubN j (fsig x) := by
  show fsubN j (fsub [x]) = _; simp [fsub]

lemma fsubN_succ_false (j : ℕ) : fsubN (j + 1) [false] = fsubN j [false] ++ fsubN j [true] := by
  rw [fsubN_succ_single]; exact fsubN_cons j false [true]

lemma fsubN_succ_true (j : ℕ) : fsubN (j + 1) [true] = fsubN j [false] := by
  rw [fsubN_succ_single]; rfl

/-! ### Lengths -/

def fl (j : ℕ) (x : Bool) : ℕ := (fsubN j [x]).length

lemma fl_succ_false (j : ℕ) : fl (j + 1) false = fl j false + fl j true := by
  unfold fl; rw [fsubN_succ_false, List.length_append]

lemma fl_succ_true (j : ℕ) : fl (j + 1) true = fl j false := by unfold fl; rw [fsubN_succ_true]

lemma fl_pos (j : ℕ) (x : Bool) : 0 < fl j x := by
  induction j generalizing x with
  | zero => simp [fl, fsubN]
  | succ j ih => cases x
                 · rw [fl_succ_false]; have := ih false; omega
                 · rw [fl_succ_true]; exact ih false

lemma fl_true_le (j : ℕ) : fl j true ≤ fl j false := by
  cases j with
  | zero => simp [fl, fsubN]
  | succ j => rw [fl_succ_true, fl_succ_false]; omega

lemma fl_false_ge (j : ℕ) : j + 1 ≤ fl j false := by
  induction j with
  | zero => simp [fl, fsubN]
  | succ j ih => rw [fl_succ_false]; have := fl_pos j true; omega

lemma fl_le_false (j : ℕ) (x : Bool) : fl j x ≤ fl j false := by
  cases x with
  | false => exact le_rfl
  | true => exact fl_true_le j

/-! ### Constants -/

def s5 : ℝ := Real.sqrt 5

lemma s5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma s5_bounds : (2236 : ℝ) / 1000 < s5 ∧ s5 < 2237 / 1000 := by
  constructor
  · rw [show (2236 : ℝ) / 1000 = Real.sqrt ((2236 / 1000) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (2237 : ℝ) / 1000 = Real.sqrt ((2237 / 1000) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `λ₂ = (1 - √5)/2`. -/
def lF : ℝ := (1 - s5) / 2

/-- `r = |λ₂|`. -/
def rF : ℝ := (s5 - 1) / 2

lemma lF_eq : lF = -rF := by unfold lF rF; ring
lemma lF_sq : lF ^ 2 = lF + 1 := by unfold lF; nlinarith [s5_sq]
lemma rF_bounds : 1 / 2 < rF ∧ rF < 1 := by unfold rF; constructor <;> linarith [s5_bounds.1, s5_bounds.2]
lemma rF_pos : 0 < rF := by linarith [rF_bounds.1]
lemma abs_lF : |lF| = rF := by rw [lF_eq, abs_neg, abs_of_pos rF_pos]

/-- Fibonacci density. -/
def lamF : ℝ := (12 - 18 * lF) / (hA - lF * hB)

lemma den_F_pos : 0 < hA - lF * hB := by
  rw [lF_eq]; have := hA_pos; have := hB_pos; have := rF_pos; nlinarith

lemma lamF_nonneg : 0 ≤ lamF := by
  unfold lamF
  apply div_nonneg _ den_F_pos.le
  rw [lF_eq]; linarith [rF_pos]

/-- `ψ_F`. -/
def psF (x : Bool) : ℝ := psiL lamF x

lemma psF_false : psF false = 12 - lamF * hA := by
  unfold psF psiL; rw [blockRows_false]; rfl
lemma psF_true : psF true = 18 - lamF * hB := by
  unfold psF psiL; rw [blockRows_true]; rfl

lemma psF_rel1 : psF false = lF * psF true := by
  rw [psF_false, psF_true]
  have h := den_F_pos
  have : lamF * (hA - lF * hB) = 12 - 18 * lF := by unfold lamF; field_simp
  linarith

lemma psF_rel2 : psF false + psF true = lF * psF false := by
  rw [psF_rel1]; linear_combination (-psF true) * lF_sq

lemma psF_ne : psF false ≠ psF true := by
  intro h
  have h1 := psF_rel1
  rw [h] at h1
  have hlf : lF ≠ 1 := by rw [lF_eq]; linarith [rF_pos]
  have ht0 : psF true = 0 := by
    have : (1 - lF) * psF true = 0 := by linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · exact absurd (by linarith : lF = 1) hlf
    · exact h2
  -- then `12 = λ h_A` and `18 = λ h_B`, i.e. `2 h_B = 3 h_A`, impossible
  rw [psF_true] at ht0
  have hf0 : psF false = 0 := by rw [h, psF_true]; linarith
  rw [psF_false] at hf0
  have e : 2 * hB = 3 * hA := by
    have hl : lamF ≠ 0 := by intro hz; rw [hz] at hf0; linarith
    have : lamF * (2 * hB - 3 * hA) = 0 := by linarith
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hl
    · linarith
  rw [hA_tt, hB_tt] at e
  have := tt_pos
  have : 2 * (7 + 2 * s2) = 3 * (4 + 2 * s2) := by
    have := mul_left_cancel₀ (ne_of_gt tt_pos) (show tt * (2 * (7 + 2 * s2)) = tt * (3 * (4 + 2 * s2)) by linarith)
    exact this
  nlinarith [s2_tight.1]

/-! ### Eigen-identity and prefix bound -/

lemma wsum_fsig (x : Bool) : wsum psF (fsig x) = lF * psF x := by
  cases x
  · simp [fsig, wsum_cons, psF_rel2]
  · simp [fsig, wsum_cons, psF_rel1]

lemma wsum_fsub (w : List Bool) : wsum psF (fsub w) = lF * wsum psF w := by
  induction w with
  | nil => simp [fsub]
  | cons x w ih =>
    rw [show fsub (x :: w) = fsig x ++ fsub w by simp [fsub], wsum_append, ih, wsum_fsig, wsum_cons]; ring

lemma wsum_fsubN (j : ℕ) (w : List Bool) : wsum psF (fsubN j w) = lF ^ j * wsum psF w := by
  induction j generalizing w with
  | zero => simp [fsubN]
  | succ j ih => rw [fsubN_succ', wsum_fsub, ih]; ring

/-- `P = |ψ_a| + |ψ_b|`. -/
def PF : ℝ := |psF false| + |psF true|

lemma abs_psF_le (x : Bool) : |psF x| ≤ PF := by
  unfold PF
  cases x
  · linarith [abs_nonneg (psF true)]
  · linarith [abs_nonneg (psF false)]

lemma PF_nonneg : 0 ≤ PF := by unfold PF; positivity

/-- Prefixes of `σ(V)`. -/
lemma take_fsub (V : List Bool) (i : ℕ) (hi : i ≤ (fsub V).length) :
    ∃ k ≤ V.length, (fsub V).take i = fsub (V.take k) ∨ (fsub V).take i = fsub (V.take k) ++ [false] := by
  induction V generalizing i with
  | nil =>
    have : i = 0 := by simpa [fsub] using hi
    subst this; exact ⟨0, le_rfl, Or.inl (by simp [fsub])⟩
  | cons x V ih =>
    have e : fsub (x :: V) = fsig x ++ fsub V := by simp [fsub]
    rw [e, List.length_append] at hi
    rw [e]
    rcases le_or_gt i (fsig x).length with h | h
    · -- inside `σ(x)`
      rw [List.take_append_of_le_length h]
      cases x
      · simp only [fsig, List.length_cons, List.length_nil] at h
        interval_cases i
        · exact ⟨0, by simp, Or.inl (by simp [fsub])⟩
        · exact ⟨0, by simp, Or.inr (by simp [fsig, fsub])⟩
        · exact ⟨1, by simp, Or.inl (by simp [fsig, fsub])⟩
      · simp only [fsig, List.length_cons, List.length_nil] at h
        interval_cases i
        · exact ⟨0, by simp, Or.inl (by simp [fsub])⟩
        · exact ⟨0, by simp, Or.inr (by simp [fsig, fsub])⟩
    · obtain ⟨k, hk, hk'⟩ := ih (i - (fsig x).length) (by omega)
      refine ⟨k + 1, by simp; omega, ?_⟩
      have ht : (fsig x ++ fsub V).take i = fsig x ++ (fsub V).take (i - (fsig x).length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      rw [ht, List.take_succ_cons, show fsub (x :: V.take k) = fsig x ++ fsub (V.take k) by simp [fsub]]
      rcases hk' with h1 | h1
      · left; rw [h1]
      · right; rw [h1, List.append_assoc]

/-- `Bpre = P / (1 - r)`. -/
def BpreF : ℝ := PF / (1 - rF)

lemma BpreF_nonneg : 0 ≤ BpreF := div_nonneg PF_nonneg (by linarith [rF_bounds.2])

lemma PF_le_Bpre : PF ≤ BpreF := by
  unfold BpreF; rw [le_div_iff₀ (by linarith [rF_bounds.2])]
  nlinarith [PF_nonneg, rF_pos]

/-- **Prefix bound.** -/
theorem prefix_bound (j : ℕ) (x : Bool) (i : ℕ) (hi : i ≤ (fsubN j [x]).length) :
    |wsum psF ((fsubN j [x]).take i)| ≤ BpreF := by
  induction j generalizing x i with
  | zero =>
    simp only [fsubN, List.length_singleton] at hi ⊢
    interval_cases i
    · simp; exact BpreF_nonneg
    · simp only [List.take_one, List.head?_cons, Option.toList_some, wsum_cons, wsum_nil, add_zero]
      exact le_trans (abs_psF_le x) PF_le_Bpre
  | succ j ih =>
    rw [fsubN_succ'] at hi ⊢
    obtain ⟨k, hk, h⟩ := take_fsub _ i hi
    have hb := ih x k hk
    have hr := rF_bounds
    have key : rF * BpreF + PF = BpreF := by
      have h1r : 1 - rF ≠ 0 := by linarith
      unfold BpreF; field_simp; ring
    rcases h with h | h
    · rw [h, wsum_fsub, abs_mul, abs_lF]
      nlinarith [PF_nonneg, abs_nonneg (wsum psF ((fsubN j [x]).take k))]
    · rw [h, wsum_append, wsum_fsub]
      simp only [wsum_cons, wsum_nil, add_zero]
      have := abs_psF_le false
      calc _ ≤ |lF * wsum psF ((fsubN j [x]).take k)| + |psF false| := abs_add_le _ _
        _ ≤ rF * BpreF + PF := by
            rw [abs_mul, abs_lF]
            have := mul_le_mul_of_nonneg_left hb rF_pos.le
            linarith
        _ = BpreF := key

/-! ### Supertile averages -/

/-- Internal partial-sum mass of the supertile `σ^j(x)`. -/
def QF (j : ℕ) (x : Bool) : ℝ := ∑ i ∈ range (fl j x), wsum psF ((fsubN j [x]).take i)

def qF (j : ℕ) (x : Bool) : ℝ := QF j x / fl j x

lemma sum_take_append (A B : List Bool) :
    ∑ i ∈ range (A ++ B).length, wsum psF ((A ++ B).take i) =
      ∑ i ∈ range A.length, wsum psF (A.take i) +
        ∑ i ∈ range B.length, (wsum psF A + wsum psF (B.take i)) := by
  rw [List.length_append, sum_range_add]
  congr 1
  · apply sum_congr rfl; intro i hi
    rw [List.take_append_of_le_length (by rw [mem_range] at hi; omega)]
  · apply sum_congr rfl; intro i _
    rw [List.take_append, List.take_of_length_le (by omega),
      show A.length + i - A.length = i by omega, wsum_append]

lemma QF_succ_false (j : ℕ) :
    QF (j + 1) false = QF j false + (fl j true : ℝ) * (lF ^ j * psF false) + QF j true := by
  unfold QF
  rw [show fl (j + 1) false = (fsubN j [false] ++ fsubN j [true]).length by
    unfold fl; rw [fsubN_succ_false], fsubN_succ_false, sum_take_append, sum_add_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul, wsum_fsubN, wsum_cons, wsum_nil, add_zero]
  unfold fl; ring

lemma QF_succ_true (j : ℕ) : QF (j + 1) true = QF j false := by
  unfold QF; rw [fl_succ_true, fsubN_succ_true]

lemma qF_zero (x : Bool) : qF 0 x = 0 := by simp [qF, QF, fl, fsubN]

lemma fl_cast_pos (j : ℕ) (x : Bool) : (0 : ℝ) < fl j x := by exact_mod_cast fl_pos j x

lemma qF_succ_true (j : ℕ) : qF (j + 1) true = qF j false := by
  unfold qF; rw [QF_succ_true, fl_succ_true]

/-- `d_{j+1} = w_j (λ₂^j ψ_a - d_j)` with `w_j = ℓ_j(b)/ℓ_{j+1}(a) ≤ 1/2`. -/
lemma qF_diff_succ (j : ℕ) : qF (j + 1) false - qF (j + 1) true =
    ((fl j true : ℝ) / fl (j + 1) false) * (lF ^ j * psF false - (qF j false - qF j true)) := by
  rw [qF_succ_true]
  unfold qF
  rw [QF_succ_false, fl_succ_false]
  have h1 := fl_cast_pos j false; have h2 := fl_cast_pos j true
  push_cast
  field_simp
  ring

/-- Constant for the geometric decay of `d_j = q_j(a) - q_j(b)`. -/
def KdF : ℝ := PF / (2 * rF - 1)

lemma KdF_nonneg : 0 ≤ KdF := div_nonneg PF_nonneg (by linarith [rF_bounds.1])

lemma qF_diff_bound (j : ℕ) : |qF j false - qF j true| ≤ KdF * rF ^ j := by
  induction j with
  | zero => rw [qF_zero, qF_zero]; simp; exact KdF_nonneg
  | succ j ih =>
    rw [qF_diff_succ]
    have hw0 : 0 ≤ (fl j true : ℝ) / fl (j + 1) false := div_nonneg (Nat.cast_nonneg _) (fl_cast_pos _ _).le
    have hw : (fl j true : ℝ) / fl (j + 1) false ≤ 1 / 2 := by
      rw [div_le_iff₀ (fl_cast_pos _ _), fl_succ_false]; push_cast
      have : (fl j true : ℝ) ≤ fl j false := by exact_mod_cast fl_true_le j
      linarith
    have hP : |lF ^ j * psF false| ≤ PF * rF ^ j := by
      rw [abs_mul, abs_pow, abs_lF, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_psF_le _) (pow_nonneg rF_pos.le j)
    have hr := rF_bounds
    have hK : KdF * (2 * rF - 1) = PF := by unfold KdF; exact div_mul_cancel₀ PF (by linarith)
    rw [abs_mul, abs_of_nonneg hw0, pow_succ]
    have hsum : |lF ^ j * psF false - (qF j false - qF j true)| ≤ PF * rF ^ j + KdF * rF ^ j :=
      le_trans (abs_sub _ _) (by linarith)
    have hrj : 0 ≤ rF ^ j := by have := rF_pos; positivity
    calc _ ≤ 1 / 2 * (PF * rF ^ j + KdF * rF ^ j) :=
          mul_le_mul hw hsum (abs_nonneg _) (by norm_num)
      _ ≤ KdF * (rF ^ j * rF) := by nlinarith [KdF_nonneg]

/-- **Limit of the supertile averages.** -/
theorem qF_limit : ∃ Sbar : ℝ, ∀ j : ℕ, ∀ x : Bool,
    |qF j x - Sbar| ≤ (KdF / (1 - rF) + KdF) * rF ^ j := by
  have hr := rF_bounds
  have hstep : ∀ j, dist (qF j false) (qF (j + 1) false) ≤ (KdF * rF) * rF ^ j := by
    intro j
    rw [Real.dist_eq, abs_sub_comm]
    have := qF_diff_bound (j + 1)
    rw [qF_succ_true] at this
    calc _ ≤ KdF * rF ^ (j + 1) := this
      _ = (KdF * rF) * rF ^ j := by ring
  obtain ⟨Sbar, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric rF (KdF * rF) hr.2 hstep)
  refine ⟨Sbar, fun j x => ?_⟩
  have h1 := dist_le_of_le_geometric_of_tendsto rF (KdF * rF) hr.2 hstep hlim j
  rw [Real.dist_eq] at h1
  have hrj : 0 ≤ rF ^ j := by have := rF_pos; positivity
  have h1' : |qF j false - Sbar| ≤ KdF / (1 - rF) * rF ^ j := by
    calc _ ≤ KdF * rF * rF ^ j / (1 - rF) := h1
      _ ≤ KdF / (1 - rF) * rF ^ j := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hr.2.le (mul_nonneg KdF_nonneg hrj)]
  have hsplit : (KdF / (1 - rF) + KdF) * rF ^ j = KdF / (1 - rF) * rF ^ j + KdF * rF ^ j := by ring
  rw [hsplit]
  cases x
  · have : 0 ≤ KdF * rF ^ j := by have := KdF_nonneg; positivity
    linarith
  · have h2 := qF_diff_bound j
    have := abs_sub_le (qF j true) (qF j false) Sbar
    rw [abs_sub_comm (qF j true) (qF j false)] at this
    linarith

end

end TorquatoStillinger
