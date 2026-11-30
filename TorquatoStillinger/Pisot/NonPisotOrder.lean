module

public import TorquatoStillinger.Pisot.VarUpper
public import TorquatoStillinger.NonPisot.Repetitive
public import TorquatoStillinger.NonPisot.Main

@[expose] public section


/-!
# The exact variance order of the non-Pisot laminate

`nonPisot_variance_upper`: there is `C` such that for every `j` and every `1 ≤ R ≤ 60 λ₁^j`,
`boxSpatialVar (Sigma7Packing omegaSub) M R (CR R) ≤ C (λ₁^j |λ₂|^j)²` for all large boxes.
Together with `omegaSub_variance_lower_bound` this gives, at `R_j = 60 λ₁^j`,

  `c (λ₁^j |λ₂|^j)² ≤ σ²(R_j) ≤ C (λ₁^j |λ₂|^j)²`,   i.e. `σ²(R_j) ≍ R_j^{2+2β}`,

so the laminate is **anti-hyperuniform with exact exponent `2 + 2β`**, `β = ln|λ₂|/ln λ₁`.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

/-- All prefix sums of `σ^m(x)` are `≤ |λ₂|^m Q₀`. -/
def Q0 : ℝ := Pconst / (-lam2 - 1) + |psi false| + |psi true|

lemma prefix_all_bound (m : ℕ) (x : Bool) (i : ℕ) :
    |wsum psi ((substN m [x]).take i)| ≤ (-lam2) ^ m * Q0 := by
  have hl2 : 1 < -lam2 := by linarith [lam2_lt_neg_one]
  have hpow : 1 ≤ (-lam2) ^ m := one_le_pow₀ hl2.le
  have hP0 : 0 ≤ Pconst / (-lam2 - 1) := div_nonneg Pconst_pos.le (by linarith)
  rcases lt_or_ge i (substN m [x]).length with h | h
  · refine le_trans (strict_prefix_bound m x i h) (le_trans (Kseq_le m) ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold Q0; linarith [abs_nonneg (psi false), abs_nonneg (psi true)]
  · rw [List.take_of_length_le h, wsum_psi_substN, abs_mul, abs_pow, abs_of_neg lam2_neg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold Q0; cases x <;> linarith [abs_nonneg (psi false), abs_nonneg (psi true)]

lemma infix_wsum_bound (V w : List Bool) (h : w <:+: V) (Pb : ℝ)
    (hP : ∀ i, |wsum psi (V.take i)| ≤ Pb) : |wsum psi w| ≤ 2 * Pb := by
  obtain ⟨s, t, rfl⟩ := h
  have h1 := hP s.length
  have h2 := hP (s.length + w.length)
  rw [List.append_assoc, List.take_left] at h1
  rw [show s.length + w.length = (s ++ w).length by simp, List.take_left] at h2
  rw [wsum_append] at h2
  have := abs_sub (wsum psi s + wsum psi w) (wsum psi s)
  rw [show wsum psi s + wsum psi w - wsum psi s = wsum psi w by ring] at this
  linarith

lemma owin_wsum (n0 : ℤ) (k : ℕ) : wsum psi (owin n0 k) = ∑ l ∈ range k, psi (omegaSub (n0 + l)) := by
  unfold owin wsum
  rw [List.map_ofFn, List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun l : ℕ => psi (omegaSub (n0 + l))) k

/-- **Window discrepancy of `omegaSub`.** -/
lemma omegaSub_window_bound (J : ℕ) (n0 : ℤ) (k : ℕ) (hk : k ≤ bLen J) :
    |∑ l ∈ range k, psiL lamBar (omegaSub (n0 + l))| ≤ 2 * ((-lam2) ^ (J + 2) * Q0) := by
  have e : ∑ l ∈ range k, psiL lamBar (omegaSub (n0 + l)) = wsum psi (owin n0 k) := by
    rw [owin_wsum]; rfl
  rw [e]
  exact infix_wsum_bound _ _ (omegaSub_legal J n0 k hk) _ (fun i => prefix_all_bound (J + 2) false i)

/-- Lengths grow like `λ₁^J`. -/
lemma lam1_pow_le_len (J : ℕ) : lam1 ^ J ≤ aLen J ∧ lam1 ^ J ≤ lam1 * bLen J := by
  have hl := lam1_pos
  have hsq := lam1_sq
  induction J with
  | zero => simp [aLen, bLen, substN]; nlinarith [lam1_pos, show (2 : ℝ) < lam1 by unfold lam1; linarith [s17_tight.1]]
  | succ J ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [aLen_succ, bLen_succ]
    push_cast
    constructor
    · -- `λ₁^{J+1} = λ₁^J + 4 λ₁^{J-1} ≤ aLen J + 4 bLen J`
      have hb : lam1 ^ J ≤ lam1 * bLen J := h2
      have : lam1 ^ (J + 1) * lam1 = lam1 ^ J * lam1 + 4 * lam1 ^ J := by
        rw [pow_succ]; nlinarith
      have h4 : 4 * lam1 ^ J ≤ 4 * (lam1 * bLen J) := by linarith
      have : lam1 ^ (J + 1) * lam1 ≤ (aLen J + 4 * bLen J) * lam1 := by nlinarith
      exact le_of_mul_le_mul_right this hl
    · rw [pow_succ]; nlinarith

set_option maxHeartbeats 2000000 in
/-- **Upper bound** for the non-Pisot laminate. -/
theorem nonPisot_variance_upper : ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (R : ℝ), 1 ≤ R → R ≤ 60 * lam1 ^ j →
    ∃ M1 : ℝ, ∀ M ≥ M1, boxSpatialVar (Sigma7Packing omegaSub) M R (CR R) ≤
      C * (lam1 ^ j * (-lam2) ^ j) ^ 2 := by
  have hL := L_pos; have hAp := hA_pos; have hBp := hB_pos
  have hl1 := lam1_pos
  have hlb := lamBar_pos_lt
  obtain ⟨r, hr⟩ : ∃ r, r = -lam2 := ⟨_, rfl⟩
  rw [← hr]
  have hr1 : 1 < r := by rw [hr]; linarith [lam2_lt_neg_one]
  have hr0 : 0 < r := by linarith
  have hQ : 0 ≤ Q0 := by
    unfold Q0; have := div_nonneg Pconst_pos.le (show (0 : ℝ) ≤ -lam2 - 1 by linarith [lam2_lt_neg_one])
    have := abs_nonneg (psi false); have := abs_nonneg (psi true); linarith
  set Sc := 2 * (r ^ 7 * Q0)
  have hSc : 0 ≤ Sc := mul_nonneg (by norm_num) (mul_nonneg (pow_pos hr0 7).le hQ)
  have hK0 : 0 ≤ (18 + lamBar * hB) * (8 * (2 / L)) := by
    have : 0 ≤ 2 / L := by positivity
    have : 0 ≤ 18 + lamBar * hB := by nlinarith [hlb.1]
    positivity
  have h6 : 0 ≤ 6 * (2 / L) := by positivity
  set C1 := (18 + lamBar * hB) * (8 * (2 / L)) + Sc * (6 * (2 / L))
  have hC1 : 0 ≤ C1 := add_nonneg hK0 (mul_nonneg hSc h6)
  refine ⟨2 * C1 ^ 2 * 3600 + 64000 * 3600, by positivity, fun j R hR1 hRj => ?_⟩
  have hpj : 1 ≤ r ^ j := one_le_pow₀ hr1.le
  have hlam1 : (256 : ℝ) / 100 ≤ lam1 := by unfold lam1; linarith [s17_tight.1]
  have hlj : 1 ≤ lam1 ^ j := one_le_pow₀ (by linarith)
  -- window lengths are within `bLen (j + 5)`
  have hKc : ∀ k ≤ Kcov R, k ≤ bLen (j + 5) := by
    intro k hk
    have h1 : (Kcov R : ℝ) ≤ 2 * R / hA + 3 := by
      unfold Kcov; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * R / hA by positivity)]
    have h2 : 2 * R / hA + 3 ≤ 30 * lam1 ^ j := by
      have : 2 * R / hA ≤ 27 * lam1 ^ j := by
        rw [div_le_iff₀ hAp]; nlinarith [hA_gt]
      linarith
    have h4 : 42 ≤ lam1 ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hlam1 4; norm_num at this ⊢; linarith
    have h3 : 30 * lam1 ^ j ≤ (bLen (j + 5) : ℝ) := by
      have := (lam1_pow_le_len (j + 5)).2
      rw [show j + 5 = (j + 4) + 1 by ring, pow_succ, mul_comm] at this
      have hb := le_of_mul_le_mul_left this hl1
      rw [pow_add] at hb
      have : 30 * lam1 ^ j ≤ lam1 ^ j * lam1 ^ 4 := by nlinarith
      linarith
    have : (k : ℝ) ≤ bLen (j + 5) := by
      have : (k : ℝ) ≤ Kcov R := by exact_mod_cast hk
      linarith
    exact_mod_cast this
  have hSm : ∀ (n0 : ℤ) (k : ℕ), k ≤ Kcov R →
      |∑ l ∈ range k, psiL lamBar (omegaSub (n0 + l))| ≤ Sc * r ^ j := by
    intro n0 k hk
    refine le_trans (omegaSub_window_bound (j + 5) n0 k (hKc k hk)) (le_of_eq ?_)
    rw [← hr]; simp only [Sc]; rw [show j + 5 + 2 = 7 + j by ring, pow_add]; ring
  obtain ⟨M1, hM1⟩ := var_upper omegaSub lamBar hlb.1.le R hR1 _ hSm
  refine ⟨M1, fun M hM => ?_⟩
  have h := hM1 M hM
  have hCR : lamBar * ∫ t in (-R)..R, chordLen R t = CR R := rfl
  rw [hCR] at h
  refine le_trans h ?_
  have hsR : Real.sqrt R ≤ R := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsR0 : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
  have hrR : R ≤ r ^ j * R := by nlinarith
  set X := r ^ j * R
  have hX0 : 0 ≤ X := by positivity
  have hV : (18 + lamBar * hB) * (8 * (2 * R / L)) + Sc * r ^ j * (6 * (2 * R / L)) ≤ C1 * X := by
    have e1 : (18 + lamBar * hB) * (8 * (2 * R / L)) = (18 + lamBar * hB) * (8 * (2 / L)) * R := by ring
    have e2 : Sc * r ^ j * (6 * (2 * R / L)) = Sc * (6 * (2 / L)) * X := by simp only [X]; ring
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left hrR hK0
    simp only [C1]; nlinarith
  have hV0 : 0 ≤ (18 + lamBar * hB) * (8 * (2 * R / L)) + Sc * r ^ j * (6 * (2 * R / L)) := by
    have : 0 ≤ (18 + lamBar * hB) * (8 * (2 * R / L)) := by
      rw [show (18 + lamBar * hB) * (8 * (2 * R / L)) = (18 + lamBar * hB) * (8 * (2 / L)) * R by ring]
      positivity
    have : 0 ≤ Sc * r ^ j * (6 * (2 * R / L)) := by
      rw [show Sc * r ^ j * (6 * (2 * R / L)) = Sc * (6 * (2 / L)) * X by simp only [X]; ring]
      exact mul_nonneg (mul_nonneg hSc h6) hX0
    linarith
  have hsq := pow_le_pow_left₀ hV0 hV 2
  set Y := lam1 ^ j * r ^ j
  have hXY : X ≤ 60 * Y := by
    simp only [X, Y]; have := mul_le_mul_of_nonneg_left hRj (pow_pos hr0 j).le; nlinarith
  have hXY2 : X ^ 2 ≤ 3600 * Y ^ 2 := by
    have := pow_le_pow_left₀ hX0 hXY 2
    calc X ^ 2 ≤ (60 * Y) ^ 2 := this
      _ = 3600 * Y ^ 2 := by ring
  have hR3 : R * Real.sqrt R ≤ X ^ 2 := by
    have : R * Real.sqrt R ≤ R ^ 2 := by
      calc R * Real.sqrt R ≤ R * R := mul_le_mul_of_nonneg_left hsR (by linarith)
        _ = R ^ 2 := by ring
    have : R ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) hrR 2
    linarith
  have hC1sq : 0 ≤ C1 ^ 2 := sq_nonneg _
  calc _ ≤ 2 * (C1 * X) ^ 2 + 64000 * (R * Real.sqrt R) := by linarith
    _ = 2 * C1 ^ 2 * X ^ 2 + 64000 * (R * Real.sqrt R) := by ring
    _ ≤ 2 * C1 ^ 2 * (3600 * Y ^ 2) + 64000 * (3600 * Y ^ 2) := by
        have := mul_le_mul_of_nonneg_left hXY2 (by positivity : (0 : ℝ) ≤ 2 * C1 ^ 2)
        have : R * Real.sqrt R ≤ 3600 * Y ^ 2 := le_trans hR3 hXY2
        nlinarith
    _ = _ := by ring


/-- **Exact variance order of the non-Pisot laminate**: at `R_j = 60 λ₁^j` (even `j ≥ 20`),
`c (λ₁^j |λ₂|^j)² ≤ σ²(R_j) ≤ C (λ₁^j |λ₂|^j)²`, i.e. `σ²(R_j) ≍ R_j^{2+2β}`. -/
theorem nonPisot_variance_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j : ℕ, 20 ≤ j → Even j →
    ∃ M1 : ℝ, ∀ M ≥ M1,
      c * (lam1 ^ j * (-lam2) ^ j) ^ 2 ≤ boxSpatialVar (Sigma7Packing omegaSub) M (60 * lam1 ^ j) (CR (60 * lam1 ^ j)) ∧
      boxSpatialVar (Sigma7Packing omegaSub) M (60 * lam1 ^ j) (CR (60 * lam1 ^ j)) ≤ C * (lam1 ^ j * (-lam2) ^ j) ^ 2 := by
  obtain ⟨C, hC, hup⟩ := nonPisot_variance_upper
  have hL := L_pos
  refine ⟨(18 / L) ^ 2 / 50000, C, by positivity, hC, fun j hj he => ?_⟩
  have hl1 : 1 ≤ lam1 ^ j := one_le_pow₀ (by unfold lam1; linarith [s17_tight.1])
  obtain ⟨M1, hM1⟩ := hup j (60 * lam1 ^ j) (by linarith) le_rfl
  obtain ⟨M2, hM2⟩ := omegaSub_variance_lower_bound j hj he (CR (60 * lam1 ^ j))
  refine ⟨max M1 M2, fun M hM => ⟨?_, hM1 M (le_trans (le_max_left _ _) hM)⟩⟩
  refine le_trans (le_of_eq ?_) (hM2 M (le_trans (le_max_right _ _) hM))
  unfold gapA
  obtain ⟨k, rfl⟩ := he
  rw [show k + k = 2 * k by ring, pow_mul, pow_mul, pow_mul, neg_sq]
  field_simp

end

end TorquatoStillinger
