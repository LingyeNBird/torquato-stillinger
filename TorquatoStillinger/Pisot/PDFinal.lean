module

public import TorquatoStillinger.Pisot.PDVariance

@[expose] public section


/-!
# The period-doubling laminate is not hyperuniform (the critical case `|λ₂| = 1`)

`periodDoubling_not_hyperuniform`: `Sigma7Packing ωPD` (slab order = two-sided period-doubling
sequence `a ↦ ab, b ↦ aa`, `λ₂ = -1`, pure point, limit-periodic) is **not** hyperuniform.
For the radii `R = 4^{N-2}`, `boxSpatialVar ≥ c R²` for all large boxes.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Finset

/-- The error term of `pd_gap_bound`. -/
def ErrPD (K : ℕ) (R : ℝ) : ℝ :=
  36 * ((2 / L) * Real.sqrt (2 * (R + hB) * hB)) +
  lamPD * (hB - hA) * ((2 / L) * Real.sqrt (2 * (R + hB) * hB)) +
  6 * (dPsi * (4 / 3 * K + 1)) * ((2 / L) * Real.sqrt (2 * (R + (hB - hA)) * (hB - hA))) +
  8 * (18 + lamPD * hB) * ((2 / L) * Real.sqrt (2 * (R + (hB - hA)) * (hB - hA)))

/-- Gap constant `γ₀ = dψ · 8/(5L)`. -/
def γ0 : ℝ := dPsi * (8 / (5 * L))

lemma γ0_pos : 0 < γ0 := by unfold γ0; have := dPsi_pos; have := L_pos; positivity

lemma chordLen_central (R z : ℝ) (hR : 0 ≤ R) (hz : |z| ≤ R / 2) : 8 / (5 * L) * R ≤ chordLen R z := by
  have hL := L_pos
  unfold chordLen
  have hz2 : z ^ 2 ≤ R ^ 2 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg z) hz 2; rw [sq_abs] at this; nlinarith
  rw [max_eq_left (by nlinarith)]
  have : 4 / 5 * R ≤ Real.sqrt (R ^ 2 - z ^ 2) := by
    rw [show 4 / 5 * R = Real.sqrt ((4 / 5 * R) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [show 8 / (5 * L) * R = 2 / L * (4 / 5 * R) by field_simp; ring]
  exact mul_le_mul_of_nonneg_left this (by positivity)

section Pair

variable (K : ℕ) (j : ℤ)

/-- Local sums equal the global vertical sum when the window is inside the local range. -/
lemma Ag_eq_Aloc (hK : 2 ≤ K) (hKe : K % 2 = 0) (R y : ℝ) (hR : 0 ≤ R) (B : ℕ)
    (hz : |blockBaseY ωPD (nsPD K j) - y| ≤ R / 2)
    (hcov : 3 * R + 2 * hA ≤ 2 * (hhPD K : ℝ) * hA)
    (hB1 : -(B : ℤ) ≤ nsPD K j - hhPD K) (hB2 : nsPD K j + hhPD K + 1 + 2 ^ K ≤ B) :
    Ag ωPD R B y = AlocPD K j R y ∧ Ag ωPD R B (y + D0PD K j) = AlocPD' K j R (y + D0PD K j) := by
  have hz2 := abs_le.mp hz
  have hAp := hA_pos
  have hP0 : (0 : ℤ) ≤ 2 ^ K := by positivity
  set h := hhPD K
  -- lower and upper anchors
  have hlo : blockBaseY ωPD (nsPD K j - h) + h * hA ≤ blockBaseY ωPD (nsPD K j) := by
    have := blockBaseY_add_nat_ge ωPD (nsPD K j - h) h
    rw [show nsPD K j - h + h = nsPD K j by ring] at this; linarith
  have hhi : blockBaseY ωPD (nsPD K j) + (h + 1) * hA ≤ blockBaseY ωPD (nsPD K j + h + 1) := by
    have := blockBaseY_add_nat_ge ωPD (nsPD K j) (h + 1)
    rw [show nsPD K j + ((h + 1 : ℕ) : ℤ) = nsPD K j + h + 1 by push_cast; ring] at this
    push_cast at this; linarith
  have hlow_far : ∀ n : ℤ, n < nsPD K j - h → blockBaseY ωPD (n + 1) ≤ y - R := by
    intro n hn
    have := blockBaseY_mono ωPD (show n + 1 ≤ nsPD K j - h by omega)
    nlinarith
  have hup_far : ∀ n : ℤ, nsPD K j + h + 1 ≤ n → y + R ≤ blockBaseY ωPD n := by
    intro n hn
    have := blockBaseY_mono ωPD hn
    nlinarith
  have hcard : (2 * h + 1 : ℕ) = ((nsPD K j - h + (2 * h + 1 : ℕ)) - (nsPD K j - h)).toNat := by omega
  constructor
  · unfold Ag AlocPD
    rw [← sum_Ico_int_eq_range' (fun n => rowChord ωPD R y n)]
    symm
    apply Finset.sum_subset
    · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; push_cast at hn; omega
    · intro n hn hnot
      simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hn hnot
      push_cast at hnot
      apply rowChord_zero_of_far ωPD R y n hR
      rcases hnot with h1 | h1
      · left; exact hlow_far n h1
      · right; exact hup_far n (by omega)
  · -- shifted window
    have hD0lo : blockBaseY ωPD (nsPD K j - h + 2 ^ K) = blockBaseY ωPD (nsPD K j - h) + D0PD K j :=
      pd_lower_shift K j (by omega) h le_rfl
    have hD0hi : blockBaseY ωPD (nsPD K j + ((h + 1 : ℕ) : ℤ) + 2 ^ K) =
        blockBaseY ωPD (nsPD K j + ((h + 1 : ℕ) : ℤ)) + D0PD K j + (hB - hA) :=
      pd_upper_shift K j (by omega) hKe (h + 1) (by omega) le_rfl
    push_cast at hD0hi
    have hAB : hA < hB := hA_lt_hB
    unfold Ag AlocPD'
    have e : ∑ i ∈ range (2 * h + 1), rowChord ωPD R (y + D0PD K j) (nsPD K j - h + i + 2 ^ K) =
        ∑ n ∈ Finset.Ico (nsPD K j - h + 2 ^ K) (nsPD K j - h + 2 ^ K + (2 * h + 1 : ℕ)),
          rowChord ωPD R (y + D0PD K j) n := by
      rw [sum_Ico_int_eq_range']; apply sum_congr rfl; intro i _; congr 1; ring
    rw [e]
    symm
    apply Finset.sum_subset
    · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; push_cast at hn; omega
    · intro n hn hnot
      simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hn hnot
      push_cast at hnot
      apply rowChord_zero_of_far ωPD R _ n hR
      rcases hnot with h1 | h1
      · left
        have := blockBaseY_mono ωPD (show n + 1 ≤ nsPD K j - h + 2 ^ K by omega)
        have := hlow_far (nsPD K j - h - 1) (by omega)
        rw [show nsPD K j - h - 1 + 1 = nsPD K j - h by ring] at this
        linarith
      · right
        have := blockBaseY_mono ωPD (show nsPD K j + (h : ℤ) + 1 + 2 ^ K ≤ n by omega)
        have := hup_far (nsPD K j + h + 1) le_rfl
        rw [show nsPD K j + ((h : ℤ) + 1) = nsPD K j + h + 1 by ring] at hD0hi
        linarith


/-- **Pointwise pair inequality.** -/
lemma pd_pair_ineq (hK : 2 ≤ K) (hKe : K % 2 = 0) (R y μ : ℝ) (hR2 : 2 * hB ≤ R) (B : ℕ)
    (hz : |blockBaseY ωPD (nsPD K j) - y| ≤ R / 2)
    (hcov : 3 * R + 2 * hA ≤ 2 * (hhPD K : ℝ) * hA) (hErr : ErrPD K R ≤ γ0 * R / 2)
    (hB1 : -(B : ℤ) ≤ nsPD K j - hhPD K) (hB2 : nsPD K j + hhPD K + 1 + 2 ^ K ≤ B) :
    (γ0 * R / 2) ^ 2 / 2 ≤ (Ag ωPD R B y - μ) ^ 2 + (Ag ωPD R B (y + D0PD K j) - μ) ^ 2 := by
  have hBp := hB_pos; have hAp := hA_pos
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨e1, e2⟩ := Ag_eq_Aloc K j hK hKe R y hR0 B hz hcov hB1 hB2
  have hcov' : 3 * R ≤ 2 * ((hhPD K : ℝ) + 1) * hA := by nlinarith
  have hg := pd_gap_bound K j hK hKe R y hR2 hz hcov'
  have hc := chordLen_central R _ hR0 hz
  have hdp := dPsi_pos
  have hmain : γ0 * R ≤ dPsi * chordLen R (blockBaseY ωPD (nsPD K j) - y) := by
    unfold γ0; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc hdp.le
  have hE : ErrPD K R = 36 * ((2 / L) * Real.sqrt (2 * (R + hB) * hB)) +
      lamPD * (hB - hA) * ((2 / L) * Real.sqrt (2 * (R + hB) * hB)) +
      6 * (dPsi * (4 / 3 * K + 1)) * ((2 / L) * Real.sqrt (2 * (R + (hB - hA)) * (hB - hA))) +
      8 * (18 + lamPD * hB) * ((2 / L) * Real.sqrt (2 * (R + (hB - hA)) * (hB - hA))) := rfl
  rw [← hE] at hg
  have hgap : γ0 * R / 2 ≤ AlocPD' K j R (y + D0PD K j) - AlocPD K j R y := by
    have := (abs_le.mp hg).2; linarith
  rw [e1, e2]
  have hγ : 0 ≤ γ0 * R / 2 := by have := γ0_pos; positivity
  have hsq : (γ0 * R / 2) ^ 2 ≤ (AlocPD' K j R (y + D0PD K j) - AlocPD K j R y) ^ 2 :=
    pow_le_pow_left₀ hγ hgap 2
  nlinarith [sq_nonneg (AlocPD K j R y + AlocPD' K j R (y + D0PD K j) - 2 * μ)]

end Pair

lemma blockBaseY_nonneg_nat (ω : ℤ → Bool) (n : ℕ) : 0 ≤ blockBaseY ω n := by
  have := blockBaseY_add_nat_ge ω 0 n
  simp only [zero_add, blockBaseY_zero, sub_zero] at this
  have := hA_pos; nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma blockBaseY_le_nat (ω : ℤ → Bool) (n : ℕ) : blockBaseY ω n ≤ n * hB := by
  have := blockBaseY_add_nat_le ω 0 n
  simp only [zero_add, blockBaseY_zero, sub_zero] at this; exact this

/-- **Integral lower bound over `[-M, M]`.** -/
theorem pd_integral_lower (K : ℕ) (hK : 2 ≤ K) (hKe : K % 2 = 0) (R μ M : ℝ) (hR1 : 1 ≤ R)
    (hR2 : 2 * hB ≤ R) (hcov : 3 * R + 2 * hA ≤ 2 * (hhPD K : ℝ) * hA)
    (hErr : ErrPD K R ≤ γ0 * R / 2) (hP : (2 : ℝ) ^ K ≤ 16 * R) (hP2 : R ≤ (2 : ℝ) ^ K * hA)
    (hRM : R ≤ M) (B : ℕ) (J : ℕ) (hJ : (J : ℝ) * (128 * R * hB) ≤ M)
    (hBcov : ∀ j : ℕ, j < J → -(B : ℤ) ≤ nsPD K j - hhPD K ∧ nsPD K j + hhPD K + 1 + 2 ^ K ≤ B) :
    J * (R * ((γ0 * R / 2) ^ 2 / 2)) ≤ ∫ y in (-M)..M, (Ag ωPD R B y - μ) ^ 2 := by
  have hBp := hB_pos; have hAp := hA_pos
  set f : ℝ → ℝ := fun y => (Ag ωPD R B y - μ) ^ 2
  have hfc : Continuous f := ((Ag_continuous ωPD R B).sub continuous_const).pow 2
  have hf0 : ∀ y, 0 ≤ f y := fun y => sq_nonneg _
  set c : ℕ → ℝ := fun j => blockBaseY ωPD (nsPD K j)
  set D : ℕ → ℝ := fun j => D0PD K j
  have hcD : ∀ j : ℕ, blockBaseY ωPD (nsPD K j + 2 ^ K) = c j + D j := by
    intro j; simp only [c, D, D0PD]; ring
  set s : ℕ → ℝ := fun i => if i % 2 = 0 then c (i / 2) - R / 2 else c (i / 2) + D (i / 2) - R / 2
  set t : ℕ → ℝ := fun i => s i + R
  -- spacing facts
  have hPnat : ((2 ^ K : ℕ) : ℤ) = (2 : ℤ) ^ K := by push_cast; ring
  have hD_ge : ∀ j : ℕ, R ≤ D j := by
    intro j
    have := blockBaseY_add_nat_ge ωPD (nsPD K j) (2 ^ K)
    rw [hPnat] at this
    have e2 : ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K := by push_cast; ring
    rw [e2] at this
    show R ≤ D0PD K j
    unfold D0PD; linarith
  have hnext : ∀ j : ℕ, c j + D j + R ≤ c (j + 1) := by
    intro j
    have e : nsPD K (j + 1 : ℕ) = (nsPD K j + 2 ^ K) + ((3 * 2 ^ K : ℕ) : ℤ) := by
      unfold nsPD; push_cast; ring
    have := blockBaseY_add_nat_ge ωPD (nsPD K j + 2 ^ K) (3 * 2 ^ K)
    rw [← e, hcD] at this
    simp only [c]
    push_cast at this ⊢
    have h3 : R ≤ 3 * 2 ^ K * hA := by nlinarith
    linarith
  have hc0 : ∀ j : ℕ, 0 ≤ c j := by
    intro j
    have hpos : (1 : ℤ) ≤ 2 ^ K * (4 * (j : ℤ) + 1) := by
      have : (1 : ℤ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
      nlinarith
    have e : nsPD K j = (((nsPD K j).toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by unfold nsPD; omega)]
    simp only [c]; rw [e]; exact blockBaseY_nonneg_nat _ _
  have hc'top : ∀ j : ℕ, j < J → c j + D j + R / 2 ≤ M := by
    intro j hj
    have hpos : 1 ≤ 2 ^ K * (4 * j + 2) := by
      have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      nlinarith
    have e : nsPD K j + 2 ^ K = ((2 ^ K * (4 * j + 2) - 1 : ℕ) : ℤ) := by
      unfold nsPD; rw [Nat.cast_sub hpos]; push_cast; ring
    have := blockBaseY_le_nat ωPD (2 ^ K * (4 * j + 2) - 1)
    rw [← e, hcD] at this
    have hjJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
    have h1 : (((2 ^ K * (4 * j + 2) - 1 : ℕ)) : ℝ) ≤ (2 : ℝ) ^ K * (4 * J) := by
      have : 2 ^ K * (4 * j + 2) - 1 ≤ 2 ^ K * (4 * j + 2) := Nat.sub_le _ _
      have h2 : (((2 ^ K * (4 * j + 2) - 1 : ℕ)) : ℝ) ≤ ((2 ^ K * (4 * j + 2) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h2
      have : (2 : ℝ) ^ K * (4 * j + 2) ≤ (2 : ℝ) ^ K * (4 * J) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      linarith
    have h3 : (2 : ℝ) ^ K * (4 * J) * hB ≤ M / 2 := by
      have := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 4 * J * hB)
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right h1 hBp.le
    linarith
  -- apply the ordered-interval lemma with `m = 2J`
  rcases Nat.eq_zero_or_pos J with h0 | hJpos
  · subst h0; simp; exact intervalIntegral.integral_nonneg (by linarith) (fun x _ => hf0 x)
  have hsum := sum_ordered_intervals_le f hfc hf0 (-M) M s t (2 * J)
    (fun i _ => by simp only [t]; linarith)
    (by
      intro i hi
      rcases Nat.even_or_odd i with ⟨r, hr⟩ | ⟨r, hr⟩
      · subst hr
        simp only [t, s, show (r + r) % 2 = 0 by omega, show (r + r + 1) % 2 = 1 by omega, ↓reduceIte,
          one_ne_zero, ↓reduceIte, show (r + r) / 2 = r by omega,
          show (r + r + 1) / 2 = r by omega]
        linarith [hD_ge r]
      · subst hr
        simp only [t, s, show (2 * r + 1) % 2 = 1 by omega, show (2 * r + 1 + 1) % 2 = 0 by omega, ↓reduceIte,
          one_ne_zero, ↓reduceIte, show (2 * r + 1) / 2 = r by omega,
          show (2 * r + 1 + 1) / 2 = r + 1 by omega]
        linarith [hnext r])
    (fun _ => by simp only [s, show 0 % 2 = 0 from rfl, ↓reduceIte, Nat.zero_div]; linarith [hc0 0])
    (fun _ => by
      simp only [t, s, show (2 * J - 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
        show (2 * J - 1) / 2 = J - 1 by omega]
      linarith [hc'top (J - 1) (by omega)])
    (by linarith)
  rw [sum_range_two_mul] at hsum
  refine le_trans ?_ hsum
  rw [show (J : ℝ) * (R * ((γ0 * R / 2) ^ 2 / 2)) = ∑ _j ∈ range J, R * ((γ0 * R / 2) ^ 2 / 2) by simp]
  apply sum_le_sum; intro j hj; rw [Finset.mem_range] at hj
  simp only [t, s, show (2 * j) % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega, ↓reduceIte,
    one_ne_zero, ↓reduceIte, show (2 * j) / 2 = j by omega,
    show (2 * j + 1) / 2 = j by omega]
  -- shift the second interval back by `D j`
  have hshift : ∫ x in (c j + D j - R / 2)..(c j + D j - R / 2 + R), f x =
      ∫ x in (c j - R / 2)..(c j - R / 2 + R), f (x + D j) := by
    rw [intervalIntegral.integral_comp_add_right f (D j)]; congr 1 <;> ring
  have hgi : IntervalIntegrable (fun x => f (x + D j)) volume (c j - R / 2) (c j - R / 2 + R) :=
    (hfc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [hshift, ← intervalIntegral.integral_add (hfc.intervalIntegrable _ _) hgi]
  have hconst : ∫ _x in (c j - R / 2)..(c j - R / 2 + R), (γ0 * R / 2) ^ 2 / 2 = R * ((γ0 * R / 2) ^ 2 / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← hconst]
  apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    ((hfc.intervalIntegrable _ _).add hgi)
  intro y hy
  obtain ⟨hb1, hb2⟩ := hBcov j hj
  exact pd_pair_ineq K j hK hKe R y μ hR2 B
    (by rw [abs_le]; simp only [c] at hy; constructor <;> linarith [hy.1, hy.2]) hcov hErr hb1 hb2



end

end TorquatoStillinger
