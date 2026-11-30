module

public import TorquatoStillinger.Pisot.PDGap

@[expose] public section


/-!
# Period doubling: quantitative gap

With `λ_PD = 42/(2h_A + h_B)` (so `2ψ_a + ψ_b = 0`), `Δ = h_B - h_A`, `dψ = ψ_b - ψ_a = 6 - λΔ`:

  `|Aloc(y) - Aloc'(y + D₀) + dψ · G(z*)| ≤ Err`,

where `Err = 30 C_g + λΔ C_g + 6 T h_s + 8 (18 + λ h_B) h_s` with `C_g = (2/L)√(2(R+h_B)h_B)`,
`h_s = (2/L)√(2(R+Δ)Δ)` (both `O(√R)`) and `T = dψ ((4/3)K + 1)` (logarithmic).
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Finset

/-- Total variation of a unimodal sequence. -/
lemma sum_abs_diff_unimodal (g : ℕ → ℝ) (m q : ℕ) (hq : q ≤ m)
    (h1 : ∀ i, i + 1 < q → g i ≤ g (i + 1)) (h2 : ∀ i, q ≤ i → i < m → g (i + 1) ≤ g i)
    (B : ℝ) (hB : ∀ i ≤ m, |g i| ≤ B) : ∑ i ∈ range m, |g (i + 1) - g i| ≤ 6 * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 (Nat.zero_le _))
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · subst h0
    have := sum_abs_diff_anti g m (fun i hi => h2 i (Nat.zero_le _) hi)
    rw [this]
    have := hB 0 (Nat.zero_le _); have := hB m le_rfl
    rw [abs_le] at *; linarith
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [show m = p + (1 + (m - (p + 1))) by omega, sum_range_add, sum_range_add, sum_range_one, add_zero]
    have a1 := sum_abs_diff_mono g p (fun i hi => h1 i (by omega))
    have a2 := sum_abs_diff_anti (fun i => g (p + 1 + i)) (m - (p + 1))
      (fun i hi => by have := h2 (p + 1 + i) (by omega) (by omega); simpa [add_assoc] using this)
    have e : ∑ x ∈ range (m - (p + 1)), |g (p + (1 + x) + 1) - g (p + (1 + x))| =
        ∑ i ∈ range (m - (p + 1)), |g (p + 1 + (i + 1)) - g (p + 1 + i)| := by
      apply sum_congr rfl; intro i _; congr 2 <;> congr 1 <;> ring
    rw [e, a2, a1, show p + 1 + (m - (p + 1)) = m by omega, add_zero]
    have b1 := hB p (by omega); have b2 := hB 0 (Nat.zero_le _); have b3 := hB (p + 1) (by omega)
    have b4 := hB m le_rfl
    have hx : |g (p + 1) - g p| ≤ 2 * B := le_trans (abs_sub _ _) (by linarith)
    rw [abs_le] at b1 b2 b3 b4
    linarith

/-- Rows of a letter versus `blockRows × Φ(z)`. -/
lemma letterRows_bound (Φ : ℝ → ℝ) (x : Bool) (z C : ℝ)
    (hC : ∀ u ∈ Icc z (z + blockHeight x), |Φ u - Φ z| ≤ C) :
    |letterRows Φ x z - blockRows x * Φ z| ≤ 18 * C := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC z ⟨le_rfl, by linarith [blockHeight_pos x]⟩)
  unfold letterRows
  rw [blockRows_eq_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k ∈ Finset.range (blockH x), 2 * C := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k hk => ?_)
        rw [Finset.mem_range] at hk
        have b1 := rowOff_mem (fun _ => x) 0 false k hk; have b2 := rowOff_mem (fun _ => x) 0 true k hk
        have a1 := hC (z + rowOff x false k) ⟨by linarith [b1.1], by linarith [b1.2]⟩
        have a2 := hC (z + rowOff x true k) ⟨by linarith [b2.1], by linarith [b2.2]⟩
        rw [show Φ (z + rowOff x false k) + Φ (z + rowOff x true k) - 2 * Φ z =
            (Φ (z + rowOff x false k) - Φ z) + (Φ (z + rowOff x true k) - Φ z) by ring]
        exact le_trans (abs_add_le _ _) (by linarith)
    _ = (blockH x : ℝ) * (2 * C) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 18 * C := by have := blockH_le_nine_real x; nlinarith

/-! ### Constants -/

def lamPD : ℝ := 42 / (2 * hA + hB)
def dPsi : ℝ := psiL lamPD true - psiL lamPD false

lemma lamPD_nonneg : 0 ≤ lamPD := by unfold lamPD; have := hA_pos; have := hB_pos; positivity

lemma dPsi_eq : dPsi = 6 - lamPD * (hB - hA) := by
  unfold dPsi psiL; rw [blockRows_true, blockRows_false]
  rw [show blockHeight true = hB from rfl, show blockHeight false = hA from rfl]; ring

lemma psi_pd_relation : 2 * psiL lamPD false + psiL lamPD true = 0 := by
  unfold psiL lamPD; rw [blockRows_true, blockRows_false]
  rw [show blockHeight true = hB from rfl, show blockHeight false = hA from rfl]
  have : 0 < 2 * hA + hB := by have := hA_pos; have := hB_pos; linarith
  field_simp; ring

lemma psiL_pd_letter (x : Bool) :
    psiL lamPD x = psiL lamPD false + dPsi * (if x then 1 else 0) := by
  unfold dPsi; cases x <;> simp

/-- `ψ`-sums over windows of `ωPD` in terms of `bcnt`. -/
lemma psi_window_pd (n0 : ℤ) (k : ℕ) :
    ∑ l ∈ range k, psiL lamPD (ωPD (n0 + l)) = dPsi * (bcnt (n0 + 1) k - k / 3) := by
  have hrel := psi_pd_relation
  have hd : dPsi = -3 * psiL lamPD false := by unfold dPsi; linarith
  rw [sum_congr rfl (fun (l : ℕ) _ => psiL_pd_letter (ωPD (n0 + (l : ℤ))))]
  unfold bcnt ωPD
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  rw [show ∑ i ∈ range k, (if pdB (n0 + 1 + i) = true then (1 : ℝ) else 0) =
      ∑ l ∈ range k, (if pdB (n0 + l + 1) = true then (1 : ℝ) else 0) by
    apply sum_congr rfl; intro l _; congr 3; ring]
  rw [hd]; ring


lemma dPsi_pos : 0 < dPsi := by
  rw [dPsi_eq]; unfold lamPD
  have := two_hB_lt_three_hA; have := hA_pos; have := hB_pos
  have h0 : 0 < 2 * hA + hB := by linarith
  rw [div_mul_eq_mul_div, sub_pos, div_lt_iff₀ h0]; nlinarith

set_option maxHeartbeats 2000000 in
/-- **Quantitative paired-window gap.** -/
theorem pd_gap_bound (K : ℕ) (j : ℤ) (hK : 2 ≤ K) (hKe : K % 2 = 0) (R y : ℝ) (hR : 2 * hB ≤ R)
    (hz : |blockBaseY ωPD (nsPD K j) - y| ≤ R / 2)
    (hcov : 3 * R ≤ 2 * ((hhPD K : ℝ) + 1) * hA) :
    |AlocPD K j R y - AlocPD' K j R (y + D0PD K j) + dPsi * chordLen R (blockBaseY ωPD (nsPD K j) - y)| ≤
      36 * ((2 / L) * Real.sqrt (2 * (R + hB) * hB)) +
      lamPD * (hB - hA) * ((2 / L) * Real.sqrt (2 * (R + hB) * hB)) +
      6 * (dPsi * (4 / 3 * K + 1)) * ((2 / L) * Real.sqrt (2 * (R + (hB - hA)) * (hB - hA))) +
      8 * (18 + lamPD * hB) * ((2 / L) * Real.sqrt (2 * (R + (hB - hA)) * (hB - hA))) := by
  have hL := L_pos
  have hAp := hA_pos; have hBp := hB_pos
  have hAB : hA < hB := hA_lt_hB
  set Δ := hB - hA with hΔ
  have hΔ0 : 0 < Δ := by linarith
  have hΔB : Δ ≤ hB := by linarith
  have hR0 : 0 < R := by linarith
  have hΔR : Δ < R := by linarith
  set lam := lamPD
  have hlam : 0 ≤ lam := lamPD_nonneg
  set zs := blockBaseY ωPD (nsPD K j) - y
  set Cg := (2 / L) * Real.sqrt (2 * (R + hB) * hB)
  set hs := (2 / L) * Real.sqrt (2 * (R + Δ) * Δ)
  set T := dPsi * (4 / 3 * K + 1)
  have hCg0 : 0 ≤ Cg := by positivity
  have hhs0 : 0 ≤ hs := by positivity
  have hdp := dPsi_pos
  have hT0 : 0 ≤ T := by positivity
  obtain ⟨hlA, hlB⟩ := pd_special_letters K j hKe
  set h := hhPD K
  have hz2 := abs_le.mp hz
  -- `G` near `z*`
  have hGz : ∀ u ∈ Icc zs (zs + hB), |chordLen R u - chordLen R zs| ≤ Cg := by
    intro u hu
    exact chordLen_diff_le' R u zs (R + hB) hB
      (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  rw [pd_gap_identity K j (by omega) hKe R y]
  -- (a) special rows
  have hsp1 := letterRows_bound (chordLen R) false zs Cg (fun u hu => hGz u ⟨hu.1, le_trans hu.2 (by
    rw [show blockHeight false = hA from rfl]; linarith)⟩)
  have hsp2 := letterRows_bound (chordLen R) true zs Cg (fun u hu => hGz u ⟨hu.1, by
    rw [show blockHeight true = hB from rfl] at hu; exact hu.2⟩)
  rw [blockRows_false] at hsp1; rw [blockRows_true] at hsp2
  -- (b) upper rows: notation
  set nl : ℕ → ℤ := fun l => nsPD K j + ((l + 1 : ℕ) : ℤ) with hnl
  set zl : ℕ → ℝ := fun l => blockBaseY ωPD (nl l) - y with hzl
  have hstep : ∀ l, zl (l + 1) = zl l + blockHeight (ωPD (nl l)) := by
    intro l; simp only [hzl, hnl]
    rw [show nsPD K j + ((l + 1 + 1 : ℕ) : ℤ) = (nsPD K j + ((l + 1 : ℕ) : ℤ)) + 1 by push_cast; ring,
      blockBaseY_succ]; ring
  have hzmono : ∀ l, zl l ≤ zl (l + 1) := fun l => by rw [hstep]; linarith [blockHeight_pos (ωPD (nl l))]
  have hzmono' : ∀ a b, a ≤ b → zl a ≤ zl b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hzmono _)
  have hz0 : zl 0 = zs + hA := by
    have e : zl 0 = blockBaseY ωPD (nsPD K j + 1) - y := by simp only [hzl, hnl]; norm_num
    rw [e, blockBaseY_succ, hlA, show blockHeight false = hA from rfl]
    show _ = (blockBaseY ωPD (nsPD K j) - y) + hA; ring
  have hzE : R ≤ zl h := by
    have := bbY_add_sum ωPD (nsPD K j + 1) h
    have hg : (h : ℝ) * hA ≤ ∑ i ∈ range h, blockHeight (ωPD (nsPD K j + 1 + i)) := by
      calc (h : ℝ) * hA = ∑ _i ∈ range h, hA := by simp
        _ ≤ _ := sum_le_sum (fun i _ => hA_le_blockHeight _)
    have e : zl h = blockBaseY ωPD (nsPD K j + 1 + h) - y := by
      simp only [hzl, hnl]; congr 2; push_cast; ring
    have e0 : blockBaseY ωPD (nsPD K j + 1) = blockBaseY ωPD (nsPD K j) + hA := by
      rw [blockBaseY_succ, hlA]; rfl
    rw [e, this, e0]
    nlinarith
  have hzlow : ∀ l, -R < zl l := by
    intro l; have := hzmono' 0 l (Nat.zero_le _); rw [hz0] at this; linarith
  -- `g_l = H(z_l)`
  set g : ℕ → ℝ := fun l => Hsh R Δ (zl l) with hg
  have hgb : ∀ l, |g l| ≤ hs := fun l => abs_Hsh_le R Δ _ hR0.le hΔ0.le
  have hgE : g h = 0 := by
    simp only [hg, Hsh]
    rw [chordLen_eq_zero_of_abs_ge hR0.le (by rw [abs_of_nonneg (by linarith)]; exact hzE),
      chordLen_eq_zero_of_abs_ge hR0.le (by rw [abs_of_nonneg (by linarith)]; linarith)]; ring
  -- the crossing index
  have hex : ∃ l, R - Δ ≤ zl l := ⟨h, by linarith⟩
  classical
  set q := Nat.find hex
  have hq : q ≤ h := Nat.find_min' hex (by linarith : R - Δ ≤ zl h)
  have hqspec : R - Δ ≤ zl q := Nat.find_spec hex
  have hbelow : ∀ l, l < q → zl l < R - Δ := fun l hl => by
    have := Nat.find_min hex hl; push_neg at this; exact this
  have habove : ∀ l, q ≤ l → R - Δ ≤ zl l := fun l hl => le_trans hqspec (hzmono' q l hl)
  have hmono_up : ∀ l, l + 1 < q → MonotoneOn (Hsh R Δ) (Icc (zl l) (zl (l + 1))) := by
    intro l hl
    exact (Hsh_mono hR0 hΔ0 hΔR).mono (Icc_subset_Icc (by linarith [hzlow l])
      (by linarith [hbelow (l + 1) hl]))
  have hmono_dn : ∀ l, q ≤ l → AntitoneOn (Hsh R Δ) (Icc (zl l) (zl (l + 1))) := by
    intro l hl
    exact (Hsh_anti hR0 hΔ0 hΔR.le).mono (fun u hu => by
      simp only [Set.mem_Ici]; linarith [habove l hl, hu.1])
  have hTV : ∑ l ∈ range h, |g (l + 1) - g l| ≤ 6 * hs := by
    apply sum_abs_diff_unimodal g h q hq _ _ hs (fun i _ => hgb i)
    · intro i hi; exact hmono_up i hi ⟨le_rfl, hzmono i⟩ ⟨hzmono i, le_rfl⟩ (hzmono i)
    · intro i hi _; exact hmono_dn i hi ⟨le_rfl, hzmono i⟩ ⟨hzmono i, le_rfl⟩ (hzmono i)
  -- block identification
  have hnext : ∀ l, blockBaseY ωPD (nl l + 1) - y = zl (l + 1) := by
    intro l; simp only [hzl, hnl]; congr 2; push_cast; ring
  -- (c) per-block errors
  set Cl : ℕ → ℝ := fun l => |g (l + 1) - g l| + (if l + 1 = q then 2 * hs else 0)
  have hblk : ∀ l, l < h →
      |epsF ωPD lam (Hsh R Δ) y (nl l) - psiL lam (ωPD (nl l)) * g l| ≤ (18 + lam * hB) * Cl l := by
    intro l _
    apply epsF_crude ωPD lam _ (Hsh_continuous R Δ) y (nl l) hlam
    intro u hu
    rw [hnext] at hu
    have e : blockBaseY ωPD (nl l) - y = zl l := rfl
    rw [e] at hu ⊢
    by_cases hc : l + 1 = q
    · simp only [Cl, hc, if_true]
      have a1 : |Hsh R Δ (zl l)| ≤ hs := hgb l
      have a2 : |Hsh R Δ u| ≤ hs := abs_Hsh_le R Δ u hR0.le hΔ0.le
      have a3 := abs_sub (Hsh R Δ u) (Hsh R Δ (zl l))
      have a4 := abs_nonneg (g q - g l)
      linarith
    · simp only [Cl, hc, if_false, add_zero]
      rcases lt_or_ge l q with hlq | hlq
      · have hm := hmono_up l (by omega)
        have a1 := hm ⟨le_rfl, hzmono l⟩ hu hu.1
        have a2 := hm hu ⟨hzmono l, le_rfl⟩ hu.2
        simp only [hg]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · have hm := hmono_dn l hlq
        have a1 := hm ⟨le_rfl, hzmono l⟩ hu hu.1
        have a2 := hm hu ⟨hzmono l, le_rfl⟩ hu.2
        simp only [hg]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hCsum : ∑ l ∈ range h, Cl l ≤ 8 * hs := by
    simp only [Cl]
    rw [sum_add_distrib]
    have : ∑ l ∈ range h, (if l + 1 = q then 2 * hs else 0) ≤ 2 * hs := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have : ((range h).filter (fun l => l + 1 = q)).card ≤ 1 := by
        apply Finset.card_le_one.mpr; intro a ha b hb; simp only [mem_filter] at ha hb; omega
      have : (((range h).filter (fun l => l + 1 = q)).card : ℝ) ≤ 1 := by exact_mod_cast this
      nlinarith
    linarith
  -- (d) `ψ`-Abel
  set S' : ℕ → ℝ := fun k => ∑ l ∈ range k, psiL lam (ωPD (nl l))
  have hS'win : ∀ k, S' k = dPsi * (bcnt (nsPD K j + 1 + 1) k - k / 3) := by
    intro k
    rw [← psi_window_pd]
    apply sum_congr rfl; intro l _; simp only [hnl]; congr 2; push_cast; ring
  have hS'b : ∀ k, k ≤ h → |S' k| ≤ T := by
    intro k hk
    rw [hS'win, abs_mul, abs_of_pos hdp]
    apply mul_le_mul_of_nonneg_left _ hdp.le
    have hpow : 2 ^ (K - 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le K 1)
    have hhh : h = 2 ^ (K - 1) - 1 := rfl
    have hk' : k ≤ 2 ^ K := by
      calc k ≤ h := hk
        _ ≤ 2 ^ (K - 1) := by rw [hhh]; exact Nat.sub_le _ _
        _ ≤ 2 ^ K := hpow
    exact bcnt_disc K k hk' _
  have habel := abel_S S' g h
  have hS'step : ∀ l, S' (l + 1) - S' l = psiL lam (ωPD (nl l)) := by
    intro l; simp only [S', sum_range_succ]; ring
  have hS'0 : S' 0 = 0 := by simp [S']
  have hL : ∑ l ∈ range h, psiL lam (ωPD (nl l)) * g l = ∑ l ∈ range h, (S' (l + 1) - S' l) * g l :=
    sum_congr rfl (fun l _ => by rw [hS'step])
  have hpsiSum : |∑ l ∈ range h, psiL lam (ωPD (nl l)) * g l| ≤ T * (6 * hs) := by
    rw [hL, habel, hgE, hS'0, mul_zero, zero_mul, sub_zero, zero_sub, abs_neg]
    calc _ ≤ ∑ l ∈ range h, |S' (l + 1) * (g (l + 1) - g l)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ range h, T * |g (l + 1) - g l| := by
          apply sum_le_sum; intro l hl; rw [Finset.mem_range] at hl
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hS'b (l + 1) (by omega)) (abs_nonneg _)
      _ = T * ∑ l ∈ range h, |g (l + 1) - g l| := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hTV hT0
  -- (e) the integral part
  have hHc : Continuous (fun t => Hsh R Δ (t - y)) := (Hsh_continuous R Δ).comp (by fun_prop)
  have hint_sum : ∑ l ∈ range h, (∫ t in (blockBaseY ωPD (nl l))..(blockBaseY ωPD (nl l + 1)), Hsh R Δ (t - y)) =
      ∫ u in (zl 0)..(zl h), Hsh R Δ u := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun l : ℕ => blockBaseY ωPD (nl l)) (f := fun t => Hsh R Δ (t - y)) (n := h)
      (fun k _ => hHc.intervalIntegrable _ _)
    have e : ∀ l : ℕ, blockBaseY ωPD (nl l + 1) = blockBaseY ωPD (nl (l + 1)) := by
      intro l; simp only [hnl]; congr 1; push_cast; ring
    simp only [e]
    rw [hsum, intervalIntegral.integral_comp_sub_right (fun u => Hsh R Δ u) y]
  have hGc : Continuous (chordLen R) := continuous_chordLen R
  have hint_val : ∫ u in (zl 0)..(zl h), Hsh R Δ u = ∫ u in (zl 0)..(zl 0 + Δ), chordLen R u := by
    unfold Hsh
    have i0 : ∫ u in (zl 0)..(zl h), (chordLen R u - chordLen R (u + Δ)) =
        (∫ u in (zl 0)..(zl h), chordLen R u) - ∫ u in (zl 0)..(zl h), chordLen R (u + Δ) :=
      intervalIntegral.integral_sub (hGc.intervalIntegrable _ _)
        (((continuous_chordLen R).comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
    rw [i0, intervalIntegral.integral_comp_add_right (fun u => chordLen R u) Δ]
    have i1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := zl 0) (b := zl 0 + Δ)
      (c := zl h) (hGc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _)
    have i2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := zl 0 + Δ) (b := zl h)
      (c := zl h + Δ) (hGc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _)
    have hz : ∫ u in (zl h)..(zl h + Δ), chordLen R u = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro u hu; rw [Set.uIcc_of_le (by linarith)] at hu
        exact chordLen_eq_zero_of_abs_ge hR0.le (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1])
    linarith
  have hint_bound : |lam * (∫ u in (zl 0)..(zl 0 + Δ), chordLen R u) - lam * Δ * chordLen R zs| ≤ lam * Δ * Cg := by
    rw [show lam * (∫ u in (zl 0)..(zl 0 + Δ), chordLen R u) - lam * Δ * chordLen R zs =
        lam * ∫ u in (zl 0)..(zl 0 + Δ), (chordLen R u - chordLen R zs) by
      rw [intervalIntegral.integral_sub (hGc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]; ring]
    rw [abs_mul, abs_of_nonneg hlam, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hlam
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := zl 0) (b := zl 0 + Δ) (C := Cg)
      (f := fun u => chordLen R u - chordLen R zs) (by
        intro u hu; rw [uIoc_of_le (by linarith)] at hu; rw [Real.norm_eq_abs]
        rw [hz0] at hu
        exact hGz u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    rw [Real.norm_eq_abs, show zl 0 + Δ - zl 0 = Δ by ring, abs_of_pos hΔ0] at this
    linarith
  -- (f) assemble the upper part
  have hU : ∑ l ∈ range h, rowSum ωPD (Hsh R Δ) y (nsPD K j + ((l + 1 : ℕ) : ℤ)) =
      ∑ l ∈ range h, epsF ωPD lam (Hsh R Δ) y (nl l) +
        lam * ∫ u in (zl 0)..(zl 0 + Δ), chordLen R u := by
    rw [← hint_val, ← hint_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro l _; unfold epsF; ring
  rw [hU]
  have heps : |∑ l ∈ range h, epsF ωPD lam (Hsh R Δ) y (nl l) -
      ∑ l ∈ range h, psiL lam (ωPD (nl l)) * g l| ≤ (18 + lam * hB) * (8 * hs) := by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ l ∈ range h, (18 + lam * hB) * Cl l :=
          le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun l hl => hblk l (mem_range.mp hl))
      _ = (18 + lam * hB) * ∑ l ∈ range h, Cl l := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hCsum (by positivity)
  have key : dPsi = 6 - lam * Δ := by rw [hΔ]; exact dPsi_eq
  have key2 : dPsi * chordLen R zs = 6 * chordLen R zs - lam * Δ * chordLen R zs := by rw [key]; ring
  rw [abs_le] at hsp1 hsp2 hint_bound heps hpsiSum ⊢
  constructor <;> linarith [hsp1.1, hsp1.2, hsp2.1, hsp2.2, hint_bound.1, hint_bound.2,
    heps.1, heps.2, hpsiSum.1, hpsiSum.2]

end

end TorquatoStillinger
