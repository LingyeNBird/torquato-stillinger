module

public import TorquatoStillinger.Geometry

@[expose] public section


/-!
# Algebraic constants for the non-Pisot substitution `a ↦ abbbb, b ↦ a`

Substitution matrix `M = [[1,1],[4,0]]` (`M x y = #x in σ(y)`), eigenvalues
`λ₁ = (1 + √17)/2`, `λ₂ = (1 - √17)/2` (`λ² = λ + 4`).

* `lamBar`: the asymptotic row density (rows per unit height) of the substitution packing;
* `psi b = (#rows of block b) - lamBar * (height of block b)`: the excess-mass functional.
  It is a left `λ₂`-eigenvector of `M`: `ψ_a + 4 ψ_b = λ₂ ψ_a` and `ψ_a = λ₂ ψ_b`.
* `coefA`, `coefB`: the decomposition `h = coefA • (λ₁, 1) + coefB • (λ₂, 1)` of the height
  vector along left eigenvectors, giving exact supertile lengths.
-/

namespace TorquatoStillinger

noncomputable section

/-- `√17`. -/
def s17 : ℝ := Real.sqrt 17

lemma s17_pos : 0 < s17 := Real.sqrt_pos.mpr (by norm_num)

@[simp] lemma s17_sq : s17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

/-- Perron–Frobenius eigenvalue `λ₁ = (1 + √17) / 2`. -/
def lam1 : ℝ := (1 + s17) / 2

/-- Second eigenvalue `λ₂ = (1 - √17) / 2 ≈ -1.5616` (non-Pisot: `|λ₂| > 1`). -/
def lam2 : ℝ := (1 - s17) / 2

lemma lam1_sq : lam1 ^ 2 = lam1 + 4 := by
  unfold lam1; nlinarith [s17_sq]

lemma lam2_sq : lam2 ^ 2 = lam2 + 4 := by
  unfold lam2; nlinarith [s17_sq]

lemma lam1_sub_lam2 : lam1 - lam2 = s17 := by unfold lam1 lam2; ring

/-- `t = √3 / √7 = √(3/7)`. -/
def tt : ℝ := s3 / s7

lemma tt_pos : 0 < tt := div_pos s3_pos s7_pos

lemma tt_sq : tt ^ 2 = 3 / 7 := by
  unfold tt; rw [div_pow, s3_sq, s7_sq]

lemma hA_tt : hA = tt * (4 + 2 * s2) := by rw [hA_eq]; unfold tt; ring

lemma hB_tt : hB = tt * (7 + 2 * s2) := by rw [hB_eq]; unfold tt; ring

/-! ### Tight numerical enclosures of the base square roots -/

lemma s2_tight : (14142135623 : ℝ) / 10 ^ 10 < s2 ∧ s2 < 14142135624 / 10 ^ 10 := by
  constructor <;> nlinarith [s2_sq, s2_pos]

lemma s17_tight : (41231056256 : ℝ) / 10 ^ 10 < s17 ∧ s17 < 41231056257 / 10 ^ 10 := by
  constructor <;> nlinarith [s17_sq, s17_pos]

lemma tt_tight : (6546536707 : ℝ) / 10 ^ 10 < tt ∧ tt < 6546536708 / 10 ^ 10 := by
  constructor <;> nlinarith [tt_sq, tt_pos]

lemma lam2_neg : lam2 < 0 := by unfold lam2; linarith [s17_tight.1]

lemma lam1_pos : 0 < lam1 := by unfold lam1; linarith [s17_pos]

/-- `|λ₂| > 1` (non-Pisot). -/
lemma lam2_lt_neg_one : lam2 < -1 := by unfold lam2; linarith [s17_tight.1]

/-- Denominator `den = (4 + 2√2) - λ₂ (7 + 2√2) > 0`. -/
def den : ℝ := (4 + 2 * s2) - lam2 * (7 + 2 * s2)

lemma den_pos : 0 < den := by
  unfold den; nlinarith [lam2_neg, s2_pos]

/-- Row density `λ̄ = (12 - 18 λ₂) / (h_A - λ₂ h_B)`. -/
def lamBar : ℝ := (12 - 18 * lam2) / (hA - lam2 * hB)

lemma hA_sub_lam2_hB : hA - lam2 * hB = tt * den := by
  rw [hA_tt, hB_tt]; unfold den; ring

lemma hA_sub_lam2_hB_pos : 0 < hA - lam2 * hB := by
  rw [hA_sub_lam2_hB]; exact mul_pos tt_pos den_pos

/-- Number of rows of a block: `m_b = 2 H_b` (`12` or `18`). -/
def blockRows (b : Bool) : ℝ := ((2 * blockH b : ℕ) : ℝ)

/-- Excess-mass functional `ψ_b = m_b - λ̄ h_b`. -/
def psi (b : Bool) : ℝ := blockRows b - lamBar * blockHeight b

lemma blockRows_false : blockRows false = 12 := by unfold blockRows blockH; norm_num

lemma blockRows_true : blockRows true = 18 := by unfold blockRows blockH; norm_num

lemma psi_false : psi false = 12 - lamBar * hA := by
  unfold psi; rw [blockRows_false]; rfl

lemma psi_true : psi true = 18 - lamBar * hB := by
  unfold psi; rw [blockRows_true]; rfl

lemma lamBar_mul : lamBar * (hA - lam2 * hB) = 12 - 18 * lam2 := by
  unfold lamBar; field_simp [ne_of_gt hA_sub_lam2_hB_pos]

/-- `ψ_a = λ₂ ψ_b`. -/
lemma psi_false_eq : psi false = lam2 * psi true := by
  rw [psi_false, psi_true]; linarith [lamBar_mul]

/-- `ψ_a + 4 ψ_b = λ₂ ψ_a` (`ψ` is a left `λ₂`-eigenvector of `M`). -/
lemma psi_rel : psi false + 4 * psi true = lam2 * psi false := by
  rw [psi_false_eq]; linear_combination (-(psi true)) * lam2_sq

/-- Closed form `ψ_b = 12 (√2 - 1) / den`. -/
lemma psi_true_eq : psi true = 12 * (s2 - 1) / den := by
  rw [psi_true, eq_div_iff (ne_of_gt den_pos)]
  have h1 := lamBar_mul
  rw [hA_sub_lam2_hB] at h1
  have h2 : lamBar * hB * den = (12 - 18 * lam2) * (7 + 2 * s2) := by
    rw [hB_tt]; linear_combination (7 + 2 * s2) * h1
  unfold den at h2 ⊢
  linear_combination -h2

/-- Coefficients of `h = A (λ₁, 1) + B (λ₂, 1)`. -/
def coefA : ℝ := (hA - lam2 * hB) / (lam1 - lam2)
def coefB : ℝ := (lam1 * hB - hA) / (lam1 - lam2)

lemma lam1_sub_lam2_pos : 0 < lam1 - lam2 := by rw [lam1_sub_lam2]; exact s17_pos

lemma hA_decomp : hA = coefA * lam1 + coefB * lam2 := by
  unfold coefA coefB; field_simp [ne_of_gt lam1_sub_lam2_pos]; ring

lemma hB_decomp : hB = coefA + coefB := by
  unfold coefA coefB; field_simp [ne_of_gt lam1_sub_lam2_pos]; ring

/-- PF lengths `p_a = A λ₁`, `p_b = A`, and second-eigen corrections `q_a = B λ₂`, `q_b = B`. -/
def pLen (b : Bool) : ℝ := if b then coefA else coefA * lam1
def qLen (b : Bool) : ℝ := if b then coefB else coefB * lam2

lemma blockHeight_decomp (b : Bool) : blockHeight b = pLen b + qLen b := by
  cases b
  · change hA = _; simp [pLen, qLen, hA_decomp]
  · change hB = _; simp [pLen, qLen, hB_decomp]

end

end TorquatoStillinger
