module

public import TorquatoStillinger.NonPisot.PackingRepetitive
public import TorquatoStillinger.PeriodicJamming
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Uniform Banach density for the non-Pisot substitution packing `Sigma7Packing omegaSub`

We prove that the linearly repetitive, strictly jammed, uniformly saturated, non-hyperuniform
packing `X = Sigma7Packing omegaSub` possesses a well-defined **uniform Banach density**
(independent of window center `x ∈ ℝ²`):

  `rhoBarSub = lamBar / L = (12 - 18 λ₂) / (L (h_A - λ₂ h_B)) ≈ 1.0442`.

Specifically, `omegaSub_has_uniform_banach_density` proves that for every `ε > 0` there exists
`M₀` such that for all `M ≥ M₀` and **every** `x : Vec2`,

  `|(X ∩ ([x.1 - M, x.1 + M] × [x.2 - M, x.2 + M])).ncard / (2 M)² - rhoBarSub| ≤ ε`.

The proof combines the `O(|λ₂|^J)` window discrepancy bound of `omegaSub` (from `omegaSub_legal`,
`strict_prefix_bound`, and `wsum_psi_substN`) with the elementary box-sandwich counting method
and `|λ₂| / λ₁ < 2 / 3 < 1`.

Together with `sigma7_decayingStrictlyJammed` and `omegaSub_packing_repetitive`, this yields the
strengthened headline counterexample `disproof_nonPisot_banach_repetitive` (also used to discharge
the upgraded `Challenge.lean` / `Solution.lean` statement surface).
-/

namespace TorquatoStillinger

open Filter
open scoped Topology

noncomputable section

/-- **Uniform Banach density** of a point set `X ⊆ ℝ²`: the point density inside `2M × 2M`
squares converges to `ρ` as `M → ∞` **uniformly over all window centres `x ∈ ℝ²`**. -/
def HasUniformBanachDensity (X : Set Vec2) (ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ x : Vec2,
    |((X ∩ (Set.Icc (x.1 - M) (x.1 + M) ×ˢ Set.Icc (x.2 - M) (x.2 + M))).ncard : ℝ) / (2 * M) ^ 2 - ρ| ≤ ε

/-- **Delone repetitivity** of a point set `X ⊆ ℝ²`: for every patch radius `R ≥ 0`, there is a
repetitivity radius `ρ` such that every `R`-box patch around any centre `c` reappears as an exact
translate within `L∞`-distance `ρ` of every point `d ∈ ℝ²`. -/
def IsDeloneRepetitive (X : Set Vec2) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ ρ : ℝ, ∀ c d : Vec2, ∃ t : Vec2,
    |c.1 + t.1 - d.1| ≤ ρ ∧ |c.2 + t.2 - d.2| ≤ ρ ∧
    ∀ x : Vec2, |x.1 - c.1| ≤ R → |x.2 - c.2| ≤ R →
      (x ∈ X ↔ (x.1 + t.1, x.2 + t.2) ∈ X)

/-- Uniform Banach density implies centered-box density convergence as `M → ∞`. -/
lemma hasUniformBanachDensity_tendsto_centered {X : Set Vec2} {ρ : ℝ}
    (h : HasUniformBanachDensity X ρ) :
    Tendsto
      (fun M : ℝ => ((X ∩ (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)).ncard : ℝ) / (2 * M) ^ 2)
      atTop (nhds ρ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := h (ε / 2) (by linarith)
  refine ⟨M₀, fun M hM => ?_⟩
  have hx := hM₀ M hM (0, 0)
  simp only [zero_sub, zero_add] at hx
  rw [Real.dist_eq]
  linarith

/-- Uniform Banach number density of the non-Pisot substitution packing `Sigma7Packing omegaSub`:
`ρ̄_sub = λ̄ / L = (12 - 18 λ₂) / (L (h_A - λ₂ h_B)) ≈ 1.0442`. -/
def rhoBarSub : ℝ := lamBar / L

private lemma block_height_bounds : 4 < hA ∧ hA < 46 / 10 ∧ 6 < hB ∧ hB < 65 / 10 := by
  rw [hA_tt, hB_tt]
  refine ⟨by nlinarith [tt_tight.1, tt_tight.2, s2_tight.1, s2_tight.2],
    by nlinarith [tt_tight.1, tt_tight.2, s2_tight.1, s2_tight.2],
    by nlinarith [tt_tight.1, tt_tight.2, s2_tight.1, s2_tight.2],
    by nlinarith [tt_tight.1, tt_tight.2, s2_tight.1, s2_tight.2]⟩

lemma lamBar_pos_and_lt_five : 0 < lamBar ∧ lamBar < 5 := by
  have hs17_5 : s17 < 5 := by linarith [s17_tight.2]
  have hl2_neg : lam2 < 0 := lam2_neg
  have hl2_lt1 : lam2 < -1 := lam2_lt_neg_one
  have hl2_gt2 : -2 < lam2 := by unfold lam2; linarith [hs17_5]
  obtain ⟨hhA4, hhA46, hhB6, hhB65⟩ := block_height_bounds
  have hden_pos : 0 < hA - lam2 * hB := hA_sub_lam2_hB_pos
  have hden_gt : 10 < hA - lam2 * hB := by nlinarith
  have hnum_pos : 0 < 12 - 18 * lam2 := by linarith
  have hnum_lt : 12 - 18 * lam2 < 48 := by linarith
  constructor
  · unfold lamBar; exact div_pos hnum_pos hden_pos
  · unfold lamBar; rw [div_lt_iff₀ hden_pos]; nlinarith

lemma rhoBarSub_pos : 0 < rhoBarSub :=
  div_pos lamBar_pos_and_lt_five.1 L_pos

/-! ### Self-contained window discrepancy and growth helpers for `omegaSub` -/

private def banach_Q0 : ℝ := Pconst / (-lam2 - 1) + |psi false| + |psi true|

private lemma banach_Q0_pos : 0 < banach_Q0 := by
  have h1 : 0 < Pconst / (-lam2 - 1) := div_pos Pconst_pos (by linarith [lam2_lt_neg_one])
  unfold banach_Q0
  linarith [abs_nonneg (psi false), abs_nonneg (psi true)]

private lemma banach_prefix_all_bound (m : ℕ) (x : Bool) (i : ℕ) :
    |wsum psi ((substN m [x]).take i)| ≤ (-lam2) ^ m * banach_Q0 := by
  have hl2 : 1 < -lam2 := by linarith [lam2_lt_neg_one]
  have hpow : 0 ≤ (-lam2) ^ m := pow_nonneg (by linarith) m
  have hP0 : 0 ≤ Pconst / (-lam2 - 1) := div_nonneg Pconst_pos.le (by linarith)
  rcases lt_or_ge i (substN m [x]).length with h | h
  · refine le_trans (strict_prefix_bound m x i h) (le_trans (Kseq_le m) ?_)
    apply mul_le_mul_of_nonneg_left _ hpow
    unfold banach_Q0; linarith [abs_nonneg (psi false), abs_nonneg (psi true)]
  · rw [List.take_of_length_le h, wsum_psi_substN, abs_mul, abs_pow, abs_of_neg lam2_neg]
    apply mul_le_mul_of_nonneg_left _ hpow
    unfold banach_Q0; cases x <;> linarith [abs_nonneg (psi false), abs_nonneg (psi true)]

private lemma banach_infix_wsum_bound (V w : List Bool) (h : w <:+: V) (Pb : ℝ)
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

private lemma banach_owin_wsum (n0 : ℤ) (k : ℕ) :
    wsum psi (owin n0 k) = ∑ l ∈ Finset.range k, psi (omegaSub (n0 + (l : ℤ))) := by
  unfold owin wsum
  rw [List.map_ofFn, List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun l : ℕ => psi (omegaSub (n0 + (l : ℤ)))) k

private lemma banach_omegaSub_window_bound (J : ℕ) (n0 : ℤ) (k : ℕ) (hk : k ≤ bLen J) :
    |∑ l ∈ Finset.range k, psi (omegaSub (n0 + (l : ℤ)))| ≤ 2 * ((-lam2) ^ (J + 2) * banach_Q0) := by
  rw [← banach_owin_wsum]
  exact banach_infix_wsum_bound _ _ (omegaSub_legal J n0 k hk) _
    (fun i => banach_prefix_all_bound (J + 2) false i)

private lemma banach_lam1_pow_le_len (J : ℕ) :
    lam1 ^ J ≤ (aLen J : ℝ) ∧ lam1 ^ J ≤ lam1 * (bLen J : ℝ) := by
  have hl := lam1_pos
  have hsq := lam1_sq
  induction J with
  | zero =>
    simp [aLen, bLen, substN]
    have : (2 : ℝ) < lam1 := by unfold lam1; linarith [s17_tight.1]
    linarith
  | succ J ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [aLen_succ, bLen_succ]
    push_cast
    constructor
    · have : lam1 ^ (J + 1) * lam1 = lam1 ^ J * lam1 + 4 * lam1 ^ J := by
        rw [pow_succ]; nlinarith
      have h4 : 4 * lam1 ^ J ≤ 4 * (lam1 * (bLen J : ℝ)) := by linarith
      have : lam1 ^ (J + 1) * lam1 ≤ ((aLen J : ℝ) + 4 * (bLen J : ℝ)) * lam1 := by nlinarith
      exact le_of_mul_le_mul_right this hl
    · rw [pow_succ]; nlinarith

private lemma banach_bLen_le_five_pow (J : ℕ) : bLen J ≤ 5 ^ J := by
  have h1 : bLen J ≤ aLen J := bLen_le_aLen J
  have h2 : aLen J ≤ 5 ^ J * aLen 0 := by
    simpa using aLen_add_le 0 J
  have h0 : aLen 0 = 1 := rfl
  rw [h0, mul_one] at h2
  omega

private lemma two_thirds_pow_small (δ : ℝ) (hδ : 0 < δ) : ∃ J₀ : ℕ, (2 / 3 : ℝ) ^ J₀ ≤ δ := by
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (2 / δ)
  refine ⟨J₀, ?_⟩
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
  have h2 : 1 / δ ≤ (3 / 2 : ℝ) ^ J₀ := by
    have hdiv : 2 / δ = 2 * (1 / δ) := by ring
    linarith [hJ₀, hbern J₀, hdiv]
  have hinv : (2 / 3 : ℝ) ^ J₀ * (3 / 2 : ℝ) ^ J₀ = 1 := by
    rw [← mul_pow]; norm_num
  have h4 : (1 : ℝ) ≤ δ * (3 / 2 : ℝ) ^ J₀ := by
    have := (div_le_iff₀ hδ).mp h2
    linarith
  have h5 : (2 / 3 : ℝ) ^ J₀ * 1 ≤ (2 / 3 : ℝ) ^ J₀ * (δ * (3 / 2 : ℝ) ^ J₀) :=
    mul_le_mul_of_nonneg_left h4 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) J₀)
  have h6 : (2 / 3 : ℝ) ^ J₀ * (δ * (3 / 2 : ℝ) ^ J₀) = δ * ((2 / 3 : ℝ) ^ J₀ * (3 / 2 : ℝ) ^ J₀) := by ring
  rw [h6, hinv, mul_one, mul_one] at h5
  exact h5

/-! ### Sharp `O(M^{β - 1})` uniform Banach density rate and main theorem -/

/-- Spectral discrepancy exponent `β = ln |λ₂| / ln λ₁ ≈ 0.4738` of the non-Pisot
substitution `a ↦ abbbb, b ↦ a`. -/
def betaSub : ℝ := Real.log (-lam2) / Real.log lam1

lemma betaSub_bounds : 0 < betaSub ∧ betaSub < 1 / 2 := by
  have hl1_gt1 : 1 < lam1 := by unfold lam1; linarith [s17_tight.1]
  have hnl2_gt1 : 1 < -lam2 := by linarith [lam2_lt_neg_one]
  have hlog1_pos : 0 < Real.log lam1 := Real.log_pos hl1_gt1
  have hlog2_pos : 0 < Real.log (-lam2) := Real.log_pos hnl2_gt1
  have hsq_lt : (-lam2) ^ 2 < lam1 := by
    unfold lam1 lam2
    have h17 := s17_sq
    have hs17 : (4 : ℝ) < s17 := by linarith [s17_tight.1]
    nlinarith only [h17, hs17]
  have hlog_sq : 2 * Real.log (-lam2) < Real.log lam1 := by
    have h1 : Real.log ((-lam2) ^ 2) < Real.log lam1 :=
      Real.log_lt_log (by positivity) hsq_lt
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  refine ⟨div_pos hlog2_pos hlog1_pos, ?_⟩
  unfold betaSub
  rw [div_lt_div_iff₀ hlog1_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hlog_sq]

set_option maxHeartbeats 800000 in
/-- Core box-sandwich density error bound: given any `M ≥ 30` and `δ > 0` with
`32 * banach_Q0 * δ ≤ 1 / 2` such that every `k`-block window with `k < 2M / hA + 4`
has discrepancy `≤ 32 * banach_Q0 * δ * M`, the density error on `x + [-M, M]²` is at most
`8 * banach_Q0 * δ + 600 / M`, uniformly in `x : Vec2`. -/
private lemma omegaSub_box_density_error_of_delta (M δ : ℝ) (hM30 : 30 ≤ M)
    (hδ_pos : 0 < δ) (hδ_1 : 32 * banach_Q0 * δ ≤ 1 / 2)
    (hdisc_all : ∀ (n_lo : ℤ) (k : ℕ), (k : ℝ) < 2 * M / hA + 4 →
      |∑ l ∈ Finset.range k, psi (omegaSub (n_lo + (l : ℤ)))| ≤ 32 * banach_Q0 * δ * M)
    (x : Vec2) :
    |((Sigma7Packing omegaSub ∩ (Set.Icc (x.1 - M) (x.1 + M) ×ˢ Set.Icc (x.2 - M) (x.2 + M))).ncard : ℝ) /
      (2 * M) ^ 2 - rhoBarSub| ≤ 8 * banach_Q0 * δ + 600 / M := by
  classical
  have hQ0 : 0 < banach_Q0 := banach_Q0_pos
  have hlb := lamBar_pos_and_lt_five
  obtain ⟨hhA4, hhA46, hhB6, hhB65⟩ := block_height_bounds
  have hL2 : 2 < L := by unfold L; linarith [s7_bounds.1]
  have hL3 : L < 3 := by unfold L; linarith [s7_bounds.2]
  have hLpos : 0 < L := L_pos
  have hhApos : 0 < hA := hA_pos
  have hMpos : 0 < M := by linarith
  -- Step 1: Locate vertical bounding blocks `n_lo, n_hi` for `[x.2 - M, x.2 + M]`
  obtain ⟨n_lo, hnlo1, hnlo2⟩ := exists_block_of_y omegaSub (x.2 - M)
  obtain ⟨n_hi, hnhi1, hnhi2⟩ := exists_block_of_y omegaSub (x.2 + M)
  have hblock_gap : n_lo + 1 < n_hi := by
    by_contra hc; push Not at hc
    have h1 : blockBaseY omegaSub (n_hi + 1) ≤ blockBaseY omegaSub (n_lo + 2) :=
      blockBaseY_mono omegaSub (by omega)
    have h2 : blockBaseY omegaSub (n_lo + 2) ≤ blockBaseY omegaSub n_lo + 2 * hB := by
      have s1 := blockBaseY_succ omegaSub (n_lo + 1)
      have s2 := blockBaseY_succ omegaSub n_lo
      rw [show n_lo + 2 = n_lo + 1 + 1 by ring, s1, s2]
      linarith [blockHeight_le_hB (omegaSub n_lo), blockHeight_le_hB (omegaSub (n_lo + 1))]
    linarith
  set k : ℕ := (n_hi + 1 - n_lo).toNat
  have hk_eq : n_lo + (k : ℤ) = n_hi + 1 := by omega
  set H_out : ℝ := blockBaseY omegaSub (n_hi + 1) - blockBaseY omegaSub n_lo
  have hH_lo : 2 * M ≤ H_out := by unfold H_out; linarith
  have hH_hi : H_out ≤ 2 * M + 2 * hB := by
    have s_lo : blockBaseY omegaSub (n_lo + 1) ≤ blockBaseY omegaSub n_lo + hB := by
      rw [blockBaseY_succ]; linarith [blockHeight_le_hB (omegaSub n_lo)]
    have s_hi : blockBaseY omegaSub (n_hi + 1) ≤ blockBaseY omegaSub n_hi + hB := by
      rw [blockBaseY_succ]; linarith [blockHeight_le_hB (omegaSub n_hi)]
    unfold H_out; linarith
  set B_M : ℝ := 2 * M / hA + 4
  have hk_lt_BM : (k : ℝ) < B_M := by
    have h1 := blockBaseY_add_nat_ge omegaSub n_lo k
    rw [hk_eq] at h1
    have h2 : (k : ℝ) * hA ≤ 2 * M + 2 * hB := by linarith [h1, hH_hi]
    have h3 : (k : ℝ) * hA < 2 * M + 4 * hA := by linarith
    have h4 : B_M * hA = 2 * M + 4 * hA := by unfold B_M; field_simp [ne_of_gt hhApos]
    nlinarith
  have hdisc_bound : |∑ l ∈ Finset.range k, psi (omegaSub (n_lo + (l : ℤ)))| ≤
      32 * banach_Q0 * δ * M := hdisc_all n_lo k hk_lt_BM
  -- Step 2: Row counts `R_in` and `R_out`
  set R_out : ℕ := ∑ n ∈ Finset.Ico n_lo (n_hi + 1), (2 * blockH (omegaSub n) : ℕ)
  set R_in : ℕ := ∑ n ∈ Finset.Ico (n_lo + 1) n_hi, (2 * blockH (omegaSub n) : ℕ)
  have hRout_eq : (R_out : ℝ) - lamBar * H_out =
      ∑ l ∈ Finset.range k, psi (omegaSub (n_lo + (l : ℤ))) := by
    have hRcast : (R_out : ℝ) = ∑ l ∈ Finset.range k, blockRows (omegaSub (n_lo + (l : ℤ))) := by
      unfold R_out
      rw [Nat.cast_sum]
      refine (Finset.sum_bij (fun (l : ℕ) _ => n_lo + (l : ℤ)) ?_ ?_ ?_ ?_).symm
      · intro l hl; simp only [Finset.mem_range] at hl; simp only [Finset.mem_Ico]; omega
      · intro a _ b _ h; omega
      · intro y hy; simp only [Finset.mem_Ico] at hy
        exact ⟨(y - n_lo).toNat, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro l _; rfl
    have hHcast : H_out = ∑ l ∈ Finset.range k, blockHeight (omegaSub (n_lo + (l : ℤ))) := by
      unfold H_out
      rw [← hk_eq, blockBaseY_add_sum]
      ring
    rw [hRcast, hHcast, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _; rfl
  have hR_diff : R_in ≤ R_out ∧ R_out ≤ R_in + 36 := by
    have hsplit : Finset.Ico n_lo (n_hi + 1) =
        insert n_lo (insert n_hi (Finset.Ico (n_lo + 1) n_hi)) := by
      ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h1 : n_lo ∉ insert n_hi (Finset.Ico (n_lo + 1) n_hi) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have h2 : n_hi ∉ Finset.Ico (n_lo + 1) n_hi := by
      simp only [Finset.mem_Ico]; omega
    have heq : R_out = 2 * blockH (omegaSub n_lo) + 2 * blockH (omegaSub n_hi) + R_in := by
      unfold R_out R_in
      rw [hsplit, Finset.sum_insert h1, Finset.sum_insert h2]; ring
    have hb : ∀ b : Bool, 2 * blockH b ≤ 18 := by intro b; cases b <;> decide
    have hb1 := hb (omegaSub n_lo)
    have hb2 := hb (omegaSub n_hi)
    omega
  have hdisc_out : |(R_out : ℝ) - lamBar * H_out| ≤ 32 * banach_Q0 * δ * M := by
    rw [hRout_eq]; exact hdisc_bound
  have hRout_lo : lamBar * (2 * M) - 32 * banach_Q0 * δ * M ≤ (R_out : ℝ) := by
    have h1 := (abs_le.mp hdisc_out).1
    nlinarith only [h1, hlb.1, hH_lo]
  have hRout_hi : (R_out : ℝ) ≤ lamBar * (2 * M) + 32 * banach_Q0 * δ * M + 70 := by
    have h1 := (abs_le.mp hdisc_out).2
    have h2 : lamBar * (2 * hB) ≤ 70 := by nlinarith only [hlb.1, hlb.2, hhB6, hhB65]
    nlinarith only [h1, h2, hlb.1, hH_hi]
  have hRin_lo : lamBar * (2 * M) - 32 * banach_Q0 * δ * M - 36 ≤ (R_in : ℝ) := by
    have : (R_out : ℝ) ≤ (R_in : ℝ) + 36 := by exact_mod_cast hR_diff.2
    linarith only [hRout_lo, this]
  -- Step 3: Horizontal integer ranges and `makeBox` sandwich
  set m_in_lo : ℤ := ⌈(x.1 - M + 15) / L⌉
  set m_in_hi : ℤ := ⌊(x.1 + M - 15) / L⌋
  set m_out_lo : ℤ := ⌊(x.1 - M - 15) / L⌋
  set m_out_hi : ℤ := ⌈(x.1 + M + 15) / L⌉ + 1
  have hm_in_card_ge : 2 * M / L - 17 ≤ ((Finset.Ico m_in_lo m_in_hi).card : ℝ) := by
    have hlo : (m_in_lo : ℝ) < (x.1 - M + 15) / L + 1 := Int.ceil_lt_add_one _
    have hhi : (x.1 + M - 15) / L - 1 < (m_in_hi : ℝ) := Int.sub_one_lt_floor _
    have hdiff : 2 * M / L - 17 ≤ (m_in_hi : ℝ) - (m_in_lo : ℝ) := by
      have h1 : (x.1 + M - 15) / L - (x.1 - M + 15) / L = (2 * M - 30) / L := by ring
      have h2 : 30 / L ≤ 15 := by rw [div_le_iff₀ hLpos]; linarith
      have h3 : (2 * M - 30) / L = 2 * M / L - 30 / L := by ring
      linarith
    have hnn : (0 : ℝ) ≤ (m_in_hi : ℝ) - (m_in_lo : ℝ) := by
      have : 20 ≤ 2 * M / L := by rw [le_div_iff₀ hLpos]; linarith
      linarith
    have hnnZ : 0 ≤ m_in_hi - m_in_lo := by
      exact_mod_cast (show (0 : ℝ) ≤ ((m_in_hi - m_in_lo : ℤ) : ℝ) by push_cast; exact hnn)
    rw [Int.card_Ico]
    have hcast : (((m_in_hi - m_in_lo).toNat : ℕ) : ℝ) = ((m_in_hi - m_in_lo : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnnZ
    rw [hcast]; push_cast; linarith
  have hm_out_card_le : ((Finset.Ico m_out_lo m_out_hi).card : ℝ) ≤ 2 * M / L + 18 := by
    have hlo : (x.1 - M - 15) / L - 1 < (m_out_lo : ℝ) := Int.sub_one_lt_floor _
    have hhi : (m_out_hi : ℝ) < (x.1 + M + 15) / L + 2 := by
      unfold m_out_hi; push_cast; linarith [Int.ceil_lt_add_one ((x.1 + M + 15) / L)]
    have hdiff : (m_out_hi : ℝ) - (m_out_lo : ℝ) ≤ 2 * M / L + 18 := by
      have h1 : (x.1 + M + 15) / L - (x.1 - M - 15) / L = (2 * M + 30) / L := by ring
      have h2 : 30 / L ≤ 15 := by rw [div_le_iff₀ hLpos]; linarith
      have h3 : (2 * M + 30) / L = 2 * M / L + 30 / L := by ring
      linarith
    rw [Int.card_Ico]
    rcases le_or_gt 0 (m_out_hi - m_out_lo) with hnnZ | hnegZ
    · have hcast : (((m_out_hi - m_out_lo).toNat : ℕ) : ℝ) = ((m_out_hi - m_out_lo : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnnZ
      rw [hcast]; push_cast; linarith
    · rw [Int.toNat_of_nonpos hnegZ.le, Nat.cast_zero]
      have : 0 ≤ 2 * M / L := by positivity
      linarith
  let makeBox : ℤ → ℤ → ℤ → ℤ → Finset (Site omegaSub) := fun a b c d =>
    (Finset.Ico a b ×ˢ Finset.Ico c d).biUnion (fun p => (blockCellSites omegaSub p.1 p.2).toFinset)
  have hcard_box : ∀ a b c d : ℤ,
      (makeBox a b c d).card =
      ((Finset.Ico c d).card) * (∑ n ∈ Finset.Ico a b, (2 * blockH (omegaSub n) : ℕ)) := by
    intro a b c d
    unfold makeBox
    rw [Finset.card_biUnion]
    · rw [Finset.sum_product]
      have hcell : ∀ n m : ℤ, (blockCellSites omegaSub n m).toFinset.card = 2 * blockH (omegaSub n) := by
        intro n m
        rw [List.toFinset_card_of_nodup (blockCellSites_nodup omegaSub n m)]
        unfold blockCellSites; simp; ring
      have h1 : ∀ n ∈ Finset.Ico a b,
          ∑ m ∈ Finset.Ico c d, (blockCellSites omegaSub n m).toFinset.card =
          (Finset.Ico c d).card * (2 * blockH (omegaSub n)) := by
        intro n _
        rw [Finset.sum_congr rfl (fun m _ => hcell n m), Finset.sum_const, smul_eq_mul]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    · intro p _ q _ hpq
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hip hiq
      simp only [List.mem_toFinset] at hip hiq
      unfold blockCellSites at hip hiq
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hip hiq
      have h1 : i.blk = p.1 ∧ i.horz = p.2 := by rcases hip with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
      have h2 : i.blk = q.1 ∧ i.horz = q.2 := by rcases hiq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
      exact hpq (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hmem_box : ∀ a b c d : ℤ, ∀ i : Site omegaSub,
      i ∈ makeBox a b c d ↔ a ≤ i.blk ∧ i.blk < b ∧ c ≤ i.horz ∧ i.horz < d := by
    intro a b c d i
    unfold makeBox blockCellSites
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Ico, List.mem_toFinset,
      List.mem_append, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨⟨n, m⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      rcases i with ⟨n, isD, layer, hlayer, m⟩
      refine ⟨(n, m), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ?_⟩
      cases isD
      · left; exact ⟨⟨layer, hlayer⟩, rfl⟩
      · right; exact ⟨⟨layer, hlayer⟩, rfl⟩
  have hx_near : ∀ i : Site omegaSub, |(sitePos omegaSub i).1 - (i.horz : ℝ) * L| ≤ 14 :=
    sitePos_x_sub_horz_L_le omegaSub
  set S_in := makeBox (n_lo + 1) n_hi m_in_lo m_in_hi
  set S_out := makeBox n_lo (n_hi + 1) m_out_lo m_out_hi
  set Target : Set Vec2 :=
    Sigma7Packing omegaSub ∩ (Set.Icc (x.1 - M) (x.1 + M) ×ˢ Set.Icc (x.2 - M) (x.2 + M))
  have hsub_in : sitePos omegaSub '' (S_in : Set (Site omegaSub)) ⊆ Target := by
    rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.mem_coe, S_in, hmem_box] at hi
    refine ⟨⟨i, rfl⟩, ?_, ?_⟩
    · have h1 := abs_le.mp (hx_near i)
      have hlo : (x.1 - M + 15) / L ≤ (m_in_lo : ℝ) := Int.le_ceil _
      have hhi : (m_in_hi : ℝ) ≤ (x.1 + M - 15) / L := Int.floor_le _
      have hlo' : x.1 - M + 15 ≤ (m_in_lo : ℝ) * L := (div_le_iff₀ hLpos).mp hlo
      have hhi' : (m_in_hi : ℝ) * L ≤ x.1 + M - 15 := (le_div_iff₀ hLpos).mp hhi
      have hi_lo : (m_in_lo : ℝ) ≤ (i.horz : ℝ) := by exact_mod_cast hi.2.2.1
      have hi_hi : (i.horz : ℝ) ≤ (m_in_hi : ℝ) := by exact_mod_cast le_of_lt hi.2.2.2
      exact ⟨by nlinarith, by nlinarith⟩
    · have hy := sitePos_y_in_block omegaSub i
      have h1 : blockBaseY omegaSub (n_lo + 1) ≤ blockBaseY omegaSub i.blk :=
        blockBaseY_mono omegaSub hi.1
      have h2 : blockBaseY omegaSub (i.blk + 1) ≤ blockBaseY omegaSub n_hi :=
        blockBaseY_mono omegaSub (by omega)
      exact ⟨by linarith, by linarith⟩
  have hsub_out : Target ⊆ sitePos omegaSub '' (S_out : Set (Site omegaSub)) := by
    rintro p ⟨⟨i, rfl⟩, hx, hy⟩
    simp only [Set.mem_Icc] at hx hy
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_coe, S_out, hmem_box]
    have hyi := sitePos_y_in_block omegaSub i
    have hxi := abs_le.mp (hx_near i)
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have h1 : blockBaseY omegaSub (i.blk + 1) ≤ blockBaseY omegaSub n_lo :=
        blockBaseY_mono omegaSub (by omega)
      linarith only [hy.1, hyi.2, h1, hnlo1]
    · by_contra hge; push Not at hge
      have h1 : blockBaseY omegaSub (n_hi + 1) ≤ blockBaseY omegaSub i.blk :=
        blockBaseY_mono omegaSub hge
      linarith only [hy.2, hyi.1, h1, hnhi2]
    · have h1 : (m_out_lo : ℝ) ≤ (x.1 - M - 15) / L := Int.floor_le _
      have h2 : (m_out_lo : ℝ) * L ≤ x.1 - M - 15 := (le_div_iff₀ hLpos).mp h1
      have h3 : (m_out_lo : ℝ) ≤ (i.horz : ℝ) := by nlinarith only [h2, hxi.2, hx.1, hLpos]
      exact_mod_cast h3
    · have h1 : (x.1 + M + 15) / L ≤ (⌈(x.1 + M + 15) / L⌉ : ℝ) := Int.le_ceil _
      have h2 : x.1 + M + 15 ≤ (⌈(x.1 + M + 15) / L⌉ : ℝ) * L := (div_le_iff₀ hLpos).mp h1
      have h3 : (i.horz : ℝ) < (m_out_hi : ℝ) := by
        unfold m_out_hi; push_cast; nlinarith only [h2, hxi.1, hx.2, hLpos]
      exact_mod_cast h3
  have hfin_out : (sitePos omegaSub '' (S_out : Set (Site omegaSub))).Finite :=
    S_out.finite_toSet.image _
  have hncard_lo : (S_in.card : ℝ) ≤ (Target.ncard : ℝ) := by
    have h1 : (sitePos omegaSub '' (S_in : Set (Site omegaSub))).ncard ≤ Target.ncard :=
      Set.ncard_le_ncard hsub_in (hfin_out.subset hsub_out)
    rw [Set.ncard_image_of_injective _ (sitePos_injective omegaSub), Set.ncard_coe_finset] at h1
    exact_mod_cast h1
  have hncard_hi : (Target.ncard : ℝ) ≤ (S_out.card : ℝ) := by
    have h1 : Target.ncard ≤ (sitePos omegaSub '' (S_out : Set (Site omegaSub))).ncard :=
      Set.ncard_le_ncard hsub_out hfin_out
    rw [Set.ncard_image_of_injective _ (sitePos_injective omegaSub), Set.ncard_coe_finset] at h1
    exact_mod_cast h1
  -- Step 4: Assemble lower and upper density bounds and divide by `(2 * M)^2`
  have hSin_card : (S_in.card : ℝ) = ((Finset.Ico m_in_lo m_in_hi).card : ℝ) * (R_in : ℝ) := by
    have := hcard_box (n_lo + 1) n_hi m_in_lo m_in_hi
    exact_mod_cast this
  have hSout_card : (S_out.card : ℝ) = ((Finset.Ico m_out_lo m_out_hi).card : ℝ) * (R_out : ℝ) := by
    have := hcard_box n_lo (n_hi + 1) m_out_lo m_out_hi
    exact_mod_cast this
  have h2M2_pos : 0 < (2 * M) ^ 2 := by positivity
  have hcard_in_pos : 0 ≤ 2 * M / L - 17 := by
    have h20 : 20 ≤ 2 * M / L := by rw [le_div_iff₀ hLpos]; linarith only [hM30, hL3]
    linarith only [h20]
  have hRin_ge0 : 0 ≤ lamBar * (2 * M) - 32 * banach_Q0 * δ * M - 36 := by
    have hlb_gt1 : 1 < lamBar := by
      unfold lamBar
      rw [one_lt_div hA_sub_lam2_hB_pos]
      have hl2_gt2 : -2 < lam2 := by unfold lam2; linarith only [s17_tight.2]
      nlinarith only [lam2_lt_neg_one, hl2_gt2, hhA46, hhB65]
    nlinarith only [hlb_gt1, hδ_1, hM30]
  have hlo_prod :
      (2 * M / L - 17) * (lamBar * (2 * M) - 32 * banach_Q0 * δ * M - 36) ≤ (Target.ncard : ℝ) := by
    have h1 := mul_le_mul hm_in_card_ge hRin_lo hRin_ge0 (le_trans hcard_in_pos hm_in_card_ge)
    linarith only [h1, hSin_card, hncard_lo]
  have hhi_prod :
      (Target.ncard : ℝ) ≤ (2 * M / L + 18) * (lamBar * (2 * M) + 32 * banach_Q0 * δ * M + 70) := by
    have h1 := mul_le_mul hm_out_card_le hRout_hi (Nat.cast_nonneg R_out) (by positivity)
    linarith only [h1, hSout_card, hncard_hi]
  have hlower : rhoBarSub - (8 * banach_Q0 * δ + 600 / M) ≤ (Target.ncard : ℝ) / (2 * M) ^ 2 := by
    rw [le_div_iff₀ h2M2_pos]
    have e1 : (rhoBarSub - (8 * banach_Q0 * δ + 600 / M)) * (2 * M) ^ 2 =
        (4 * lamBar / L) * M ^ 2 - 32 * banach_Q0 * δ * M ^ 2 - 2400 * M := by
      unfold rhoBarSub; field_simp [ne_of_gt hLpos, ne_of_gt hMpos]; ring
    have e2 : (2 * M / L - 17) * (lamBar * (2 * M) - 32 * banach_Q0 * δ * M - 36) =
        (4 * lamBar / L) * M ^ 2 - (64 * banach_Q0 * δ / L) * M ^ 2 -
        (34 * lamBar + 72 / L - 544 * banach_Q0 * δ) * M + 612 := by
      field_simp [ne_of_gt hLpos]; ring
    have hQδ_nn : 0 ≤ banach_Q0 * δ := mul_nonneg hQ0.le hδ_pos.le
    have hterm1 : (64 * banach_Q0 * δ / L) * M ^ 2 ≤ 32 * banach_Q0 * δ * M ^ 2 := by
      have hdiv : 64 * banach_Q0 * δ / L ≤ 32 * banach_Q0 * δ := by
        rw [div_le_iff₀ hLpos]; nlinarith only [hQδ_nn, hL2]
      exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg M)
    have h72 : 72 / L ≤ 36 := by rw [div_le_iff₀ hLpos]; linarith only [hL2]
    have hterm_M : (34 * lamBar + 72 / L - 544 * banach_Q0 * δ) * M ≤ 2400 * M := by
      have hcoef : 34 * lamBar + 72 / L - 544 * banach_Q0 * δ ≤ 2400 := by
        linarith only [hlb.2, h72, hQδ_nn]
      nlinarith only [hcoef, hMpos]
    linarith only [e1, e2, hterm1, hterm_M, hlo_prod]
  have hupper : (Target.ncard : ℝ) / (2 * M) ^ 2 ≤ rhoBarSub + (8 * banach_Q0 * δ + 600 / M) := by
    rw [div_le_iff₀ h2M2_pos]
    have e1 : (rhoBarSub + (8 * banach_Q0 * δ + 600 / M)) * (2 * M) ^ 2 =
        (4 * lamBar / L) * M ^ 2 + 32 * banach_Q0 * δ * M ^ 2 + 2400 * M := by
      unfold rhoBarSub; field_simp [ne_of_gt hLpos, ne_of_gt hMpos]; ring
    have e2 : (2 * M / L + 18) * (lamBar * (2 * M) + 32 * banach_Q0 * δ * M + 70) =
        (4 * lamBar / L) * M ^ 2 + (64 * banach_Q0 * δ / L) * M ^ 2 +
        (36 * lamBar + 140 / L + 576 * banach_Q0 * δ) * M + 1260 := by
      field_simp [ne_of_gt hLpos]; ring
    have hQδ_nn : 0 ≤ banach_Q0 * δ := mul_nonneg hQ0.le hδ_pos.le
    have hterm1 : (64 * banach_Q0 * δ / L) * M ^ 2 ≤ 32 * banach_Q0 * δ * M ^ 2 := by
      have hdiv : 64 * banach_Q0 * δ / L ≤ 32 * banach_Q0 * δ := by
        rw [div_le_iff₀ hLpos]; nlinarith only [hQδ_nn, hL2]
      exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg M)
    have h140 : 140 / L ≤ 70 := by rw [div_le_iff₀ hLpos]; linarith only [hL2]
    have h576 : 576 * banach_Q0 * δ ≤ 18 := by linarith only [hδ_1]
    have hterm_M : (36 * lamBar + 140 / L + 576 * banach_Q0 * δ) * M + 1260 ≤ 2400 * M := by
      have hcoef : 36 * lamBar + 140 / L + 576 * banach_Q0 * δ ≤ 300 := by
        linarith only [hlb.2, h140, h576]
      nlinarith only [hcoef, hM30]
    linarith only [e1, e2, hterm1, hterm_M, hhi_prod]
  rw [abs_le]
  exact ⟨by linarith only [hlower], by linarith only [hupper]⟩

/-- **Sharp `O(M^{β - 1})` uniform Banach density convergence rate for `Sigma7Packing omegaSub`.**
Keeping the exact power-law scaling `|λ₂|^J = (λ₁^J)^β ≤ (2 M)^β` yields the quantitative rate
`|N(x + [-M, M]²) / (2 M)² - rhoBarSub| ≤ C · M^{β - 1}` (`β - 1 ≈ -0.5262`), uniformly in `x ∈ ℝ²`. -/
theorem omegaSub_uniform_banach_density_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ x : Vec2,
      |((Sigma7Packing omegaSub ∩ (Set.Icc (x.1 - M) (x.1 + M) ×ˢ Set.Icc (x.2 - M) (x.2 + M))).ncard : ℝ) /
        (2 * M) ^ 2 - rhoBarSub| ≤ C * M ^ (betaSub - 1) := by
  have hQ0 : 0 < banach_Q0 := banach_Q0_pos
  have hβ := betaSub_bounds
  obtain ⟨hhA4, _, _, _⟩ := block_height_bounds
  have hhApos : 0 < hA := hA_pos
  have hl1_pos : 0 < lam1 := lam1_pos
  have hl1_gt1 : 1 < lam1 := by unfold lam1; linarith [s17_tight.1]
  have hl1_lt3 : lam1 < 3 := by unfold lam1; linarith [s17_tight.2]
  have hnl2_pos : 0 < -lam2 := by linarith [lam2_neg]
  have hnl2_lt2 : -lam2 < 2 := by unfold lam2; linarith [s17_tight.2]
  refine ⟨8 * banach_Q0 + 600, by positivity, max 30 ((64 * banach_Q0) ^ 2), by positivity, ?_⟩
  intro M hM x
  have hM30 : 30 ≤ M := le_trans (le_max_left _ _) hM
  have hMsq : (64 * banach_Q0) ^ 2 ≤ M := le_trans (le_max_right _ _) hM
  have hMpos : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  set δ : ℝ := M ^ (betaSub - 1)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hMpos _
  -- Since `betaSub < 1/2`, `M^(betaSub - 1) ≤ M^(-1/2) = 1 / √M ≤ 1 / (64 * banach_Q0)`
  have hδ_le_inv_sqrt : δ ≤ (Real.sqrt M)⁻¹ := by
    have h1 : M ^ (betaSub - 1) ≤ M ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by linarith [hβ.2])
    have h2 : M ^ (-(1 / 2 : ℝ)) = (Real.sqrt M)⁻¹ := by
      rw [Real.rpow_neg hMpos.le, Real.sqrt_eq_rpow]
    linarith only [h1, h2]
  have hsqrt_ge : 64 * banach_Q0 ≤ Real.sqrt M := by
    have h1 := Real.sqrt_le_sqrt hMsq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hδ_1 : 32 * banach_Q0 * δ ≤ 1 / 2 := by
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
    have hinv_le : (Real.sqrt M)⁻¹ ≤ (64 * banach_Q0)⁻¹ :=
      inv_anti₀ (by positivity) hsqrt_ge
    have h1 : δ ≤ (64 * banach_Q0)⁻¹ := le_trans hδ_le_inv_sqrt hinv_le
    have h2 : 32 * banach_Q0 * δ ≤ 32 * banach_Q0 * (64 * banach_Q0)⁻¹ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 32 * banach_Q0 * (64 * banach_Q0)⁻¹ = 1 / 2 := by
      field_simp [ne_of_gt hQ0]; ring
    linarith only [h2, h3]
  -- Window discrepancy bound via `(-lam2)^J = (lam1^J)^betaSub ≤ (2 M)^betaSub ≤ 2 M^betaSub`
  have hdisc_all : ∀ (n_lo : ℤ) (k : ℕ), (k : ℝ) < 2 * M / hA + 4 →
      |∑ l ∈ Finset.range k, psi (omegaSub (n_lo + (l : ℤ)))| ≤ 32 * banach_Q0 * δ * M := by
    intro n_lo k hk_lt_BM
    set B_M : ℝ := 2 * M / hA + 4
    have hex_J : ∃ N : ℕ, B_M ≤ (bLen N : ℝ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt B_M
      exact ⟨N, le_trans (le_of_lt hN) (by exact_mod_cast bLen_ge N)⟩
    set J1 : ℕ := Nat.find hex_J
    have hJ1_spec : B_M ≤ (bLen J1 : ℝ) := Nat.find_spec hex_J
    have hJ1_ne0 : J1 ≠ 0 := by
      intro h0; rw [h0] at hJ1_spec
      have hb0 : (bLen 0 : ℝ) = 1 := by simp [bLen, substN]
      rw [hb0] at hJ1_spec
      have : (0 : ℝ) < 2 * M / hA := by positivity
      unfold B_M at hJ1_spec; linarith
    set J : ℕ := J1 - 1
    have hJ_succ : J + 1 = J1 := by omega
    have hJ_lo : (bLen J : ℝ) < B_M := by
      by_contra hge; push Not at hge
      exact Nat.find_min hex_J (show J < J1 by omega) hge
    have hJ_hi : B_M ≤ (bLen (J + 1) : ℝ) := by rwa [hJ_succ]
    have hk_le_bLen : k ≤ bLen (J + 1) := by
      have : (k : ℝ) ≤ (bLen (J + 1) : ℝ) := le_of_lt (lt_of_lt_of_le hk_lt_BM hJ_hi)
      exact_mod_cast this
    have hw := banach_omegaSub_window_bound (J + 1) n_lo k hk_le_bLen
    have hlam1_J : lam1 ^ J ≤ 2 * M := by
      have h1 : lam1 ^ J ≤ lam1 * (bLen J : ℝ) := (banach_lam1_pow_le_len J).2
      have h2 : lam1 * (bLen J : ℝ) ≤ lam1 * B_M :=
        mul_le_mul_of_nonneg_left (le_of_lt hJ_lo) hl1_pos.le
      have h3 : B_M ≤ M / 2 + 4 := by
        unfold B_M
        have : 2 * M / hA ≤ M / 2 := by rw [div_le_iff₀ hhApos]; nlinarith
        linarith
      have h4 : lam1 * B_M ≤ 2 * M := by
        have hBM0 : 0 ≤ B_M := by unfold B_M; positivity
        nlinarith
      linarith
    have hnl2_J_eq : (-lam2) ^ J = (lam1 ^ J) ^ betaSub := by
      have hlog1_ne : Real.log lam1 ≠ 0 := ne_of_gt (Real.log_pos hl1_gt1)
      rw [← Real.rpow_natCast (-lam2) J, Real.rpow_def_of_pos hnl2_pos,
          Real.rpow_def_of_pos (pow_pos hl1_pos J), Real.log_pow]
      congr 1; unfold betaSub; field_simp [hlog1_ne]
    have hnl2_J_le : (-lam2) ^ J ≤ 2 * M ^ betaSub := by
      rw [hnl2_J_eq]
      have h1 : (lam1 ^ J) ^ betaSub ≤ (2 * M) ^ betaSub :=
        Real.rpow_le_rpow (pow_nonneg hl1_pos.le J) hlam1_J hβ.1.le
      have h2 : (2 * M) ^ betaSub = (2 : ℝ) ^ betaSub * M ^ betaSub :=
        Real.mul_rpow (by norm_num) hMpos.le
      have h3 : (2 : ℝ) ^ betaSub ≤ 2 := by
        calc (2 : ℝ) ^ betaSub ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hβ.2])
          _ = 2 := Real.rpow_one 2
      have h4 : (2 : ℝ) ^ betaSub * M ^ betaSub ≤ 2 * M ^ betaSub :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hMpos _).le
      linarith only [h1, h2, h4]
    have hδM : δ * M = M ^ betaSub := by
      unfold δ
      rw [Real.rpow_sub hMpos, Real.rpow_one, div_mul_cancel₀ _ (ne_of_gt hMpos)]
    have hcube : (-lam2) ^ 3 ≤ 8 := by
      calc (-lam2) ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ hnl2_pos.le hnl2_lt2.le 3
        _ = 8 := by norm_num
    have hpow_le : (-lam2) ^ (J + 1 + 2) ≤ 16 * δ * M := by
      have hsplit : (-lam2) ^ (J + 1 + 2) = (-lam2) ^ 3 * (-lam2) ^ J := by
        rw [show J + 1 + 2 = 3 + J by omega, pow_add]
      rw [hsplit]
      have h1 := mul_le_mul hcube hnl2_J_le (pow_nonneg hnl2_pos.le J) (by norm_num)
      linarith only [h1, hδM]
    nlinarith only [hw, hpow_le, hQ0]
  have herr := omegaSub_box_density_error_of_delta M δ hM30 hδ_pos hδ_1 hdisc_all x
  have hinv_le_δ : 1 / M ≤ δ := by
    have h1 : 1 / M = M ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith [hβ.1])
  have h600 : 600 / M ≤ 600 * δ := by
    have : 600 / M = 600 * (1 / M) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hinv_le_δ (by norm_num)
  linarith only [herr, h600]

/-- **Uniform Banach density of `Sigma7Packing omegaSub`.**
The number density inside `[x.1 - M, x.1 + M] × [x.2 - M, x.2 + M]` converges to
`rhoBarSub = lamBar / L` as `M → ∞`, **uniformly over all window centres `x ∈ ℝ²`**. -/
theorem omegaSub_has_uniform_banach_density :
    HasUniformBanachDensity (Sigma7Packing omegaSub) rhoBarSub := by
  intro ε hε
  obtain ⟨C, hC, M₁, hM₁, hrate⟩ := omegaSub_uniform_banach_density_rate
  have hβ := betaSub_bounds
  refine ⟨max M₁ (max 1 ((C / ε) ^ 2)), fun M hM x => ?_⟩
  have hM_ge1 : M₁ ≤ M := le_trans (le_max_left _ _) hM
  have hM_1 : 1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM_sq : (C / ε) ^ 2 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hMpos : 0 < M := by linarith
  have h1 := hrate M hM_ge1 x
  have hpow : M ^ (betaSub - 1) ≤ (Real.sqrt M)⁻¹ := by
    have ha : M ^ (betaSub - 1) ≤ M ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hM_1 (by linarith [hβ.2])
    have hb : M ^ (-(1 / 2 : ℝ)) = (Real.sqrt M)⁻¹ := by
      rw [Real.rpow_neg hMpos.le, Real.sqrt_eq_rpow]
    linarith only [ha, hb]
  have hsqrt : C / ε ≤ Real.sqrt M := by
    have := Real.sqrt_le_sqrt hM_sq
    rwa [Real.sqrt_sq (by positivity)] at this
  have h2 : C * (Real.sqrt M)⁻¹ ≤ ε := by
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
    rw [mul_inv_le_iff₀ hsqrt_pos]
    have := (div_le_iff₀ hε).mp hsqrt
    linarith only [this]
  exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hpow hC.le) h2)

/-- Centered-box density convergence of `Sigma7Packing omegaSub`, as an immediate corollary of
uniform Banach density. -/
theorem omegaSub_has_centered_box_density :
    Tendsto
      (fun M : ℝ => ((Sigma7Packing omegaSub ∩ (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)).ncard : ℝ) / (2 * M) ^ 2)
      atTop (nhds rhoBarSub) :=
  hasUniformBanachDensity_tendsto_centered omegaSub_has_uniform_banach_density

/-- `Sigma7Packing omegaSub` satisfies the packaged `IsDeloneRepetitive` predicate. -/
theorem omegaSub_isDeloneRepetitive : IsDeloneRepetitive (Sigma7Packing omegaSub) :=
  omegaSub_packing_repetitive

/-- **Primary headline counterexample (Banach density + Delone repetitivity + decaying jamming).**
`Sigma7Packing omegaSub` is an infinite, valid, uniformly saturated, strictly jammed packing
(including horizontally periodic, vertically decaying strict jamming for every horizontal repeat
`M₀ ≥ 1`) with positive **uniform Banach density** `rhoBarSub ≈ 1.0442`, linearly repetitive slab
order, and Delone repetitivity of the point set, yet it is **not** hyperuniform. -/
theorem disproof_nonPisot_banach_repetitive :
    (Sigma7Packing omegaSub).Infinite ∧
    IsSpherePacking (Sigma7Packing omegaSub) ∧
    IsUniformlySaturated (Sigma7Packing omegaSub) ∧
    IsSaturated (Sigma7Packing omegaSub) ∧
    IsStrictlyJammed (Sigma7Packing omegaSub) ∧
    (∀ M₀ : ℕ, 0 < M₀ → IsDecayingStrictlyJammed (Sigma7Packing omegaSub) ((M₀ : ℝ) * L)) ∧
    HasUniformBanachDensity (Sigma7Packing omegaSub) rhoBarSub ∧
    0 < rhoBarSub ∧
    IsDeloneRepetitive (Sigma7Packing omegaSub) ∧
    ¬ IsHyperuniformDeterministic (Sigma7Packing omegaSub) := by
  obtain ⟨hinf, hpack, husat, hjam, _, _, hnot⟩ := disproof_nonPisot_substitution
  exact ⟨hinf, hpack, husat, sigma7_isSaturated omegaSub, hjam,
    fun M₀ hM₀ => sigma7_decayingStrictlyJammed omegaSub M₀ hM₀,
    omegaSub_has_uniform_banach_density, rhoBarSub_pos,
    omegaSub_isDeloneRepetitive, hnot⟩

end

end TorquatoStillinger
