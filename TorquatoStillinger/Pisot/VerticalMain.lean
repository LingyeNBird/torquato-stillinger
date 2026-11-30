import TorquatoStillinger.Pisot.Vertical
import TorquatoStillinger.Pisot.Abel

/-!
# Vertical part, step 2: `(B)(H)(U) ⇒ |A(y)| = o(R)` uniformly in `y`

Hypotheses (`VertHyp ω λ`), with `ψ_λ = 2H - λ h`:

* `S` is a primitive of `ψ_λ ∘ ω` and `|S| ≤ B_s` (**bounded discrepancy**);
* the heights have a mean `h̄ > 0` with bounded window discrepancy `B₁`;
* `W_n = m_λ(ω_n) - S_{n+1} h(ω_n)` has **uniform Cesàro means** `W̄`.

Then for every `η > 0` and all large `R`, every covering block window satisfies
`|Σ ε_n| ≤ η R`, i.e. `|Σ rowChord - λ ∫ G| ≤ η R`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Finset

/-- Hypotheses of the vertical estimate. -/
structure VertHyp (ω : ℤ → Bool) (lam : ℝ) where
  S : ℤ → ℝ
  hS : ∀ n, S (n + 1) = S n + psiL lam (ω n)
  Bs : ℝ
  hSb : ∀ n, |S n| ≤ Bs
  hbar : ℝ
  hbar_pos : 0 < hbar
  B1 : ℝ
  hB1 : ∀ (n0 : ℤ) (ℓ : ℕ), |∑ i ∈ range ℓ, (blockHeight (ω (n0 + i)) - hbar)| ≤ B1
  Wbar : ℝ
  hW : ∀ ε > 0, ∃ ℓ0 : ℕ, ∀ (n0 : ℤ) (ℓ : ℕ), ℓ0 ≤ ℓ →
    |∑ i ∈ range ℓ, (mL lam (ω (n0 + i)) - S (n0 + i + 1) * blockHeight (ω (n0 + i)) - Wbar)| ≤ ε * ℓ

lemma abs_mL_le (lam : ℝ) (hlam : 0 ≤ lam) (b : Bool) : |mL lam b| ≤ 18 * hB + lam * hB ^ 2 := by
  -- every row offset lies in `[0, h_b) ⊆ [0, h_B]`
  have hoff : ∀ isD : Bool, ∀ k < blockH b, 0 ≤ rowOff b isD k ∧ rowOff b isD k ≤ hB := by
    intro isD k hk
    have := rowOff_mem (fun _ => b) 0 isD k hk
    exact ⟨this.1, le_trans this.2.le (blockHeight_le_hB b)⟩
  have hs : 0 ≤ ∑ k ∈ range (blockH b), (rowOff b false k + rowOff b true k) ∧
      ∑ k ∈ range (blockH b), (rowOff b false k + rowOff b true k) ≤ 18 * hB := by
    constructor
    · exact sum_nonneg (fun k hk => by
        rw [Finset.mem_range] at hk; linarith [(hoff false k hk).1, (hoff true k hk).1])
    · calc _ ≤ ∑ _k ∈ range (blockH b), 2 * hB := sum_le_sum (fun k hk => by
            rw [Finset.mem_range] at hk; linarith [(hoff false k hk).2, (hoff true k hk).2])
        _ = (blockH b : ℝ) * (2 * hB) := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ 18 * hB := by have := blockH_le_nine_real b; have := hB_pos; nlinarith
  have hh := blockHeight_le_hB b; have hh0 := blockHeight_pos b
  have : blockHeight b ^ 2 ≤ hB ^ 2 := pow_le_pow_left₀ hh0.le hh 2
  unfold mL; rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]

/-- **Sequence-level vertical estimate** (no packing notation). -/
theorem seq_vertical (R τ ε Bs Kr Ke hbar B1 Wbar CW : ℝ) (ℓ0 K P Q : ℕ)
    (z hs ps mm eps S' : ℕ → ℝ)
    (hR : 0 < R) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 2) (hD : hB ≤ τ ^ 2 * R) (hR4 : 4 * hB ≤ R)
    (hε : 0 ≤ ε) (hBs : 0 ≤ Bs) (hKr : 0 ≤ Kr) (hKe : 0 ≤ Ke) (hhbar : 0 < hbar)
    (hPQ : P ≤ Q) (hQK : Q ≤ K)
    (hstep : ∀ i, z (i + 1) - z i = hs i) (hs_pos : ∀ i, 0 < hs i) (hs_le : ∀ i, hs i ≤ hB)
    (hz0 : z 0 ≤ -R) (hzK : R ≤ z K)
    (hzP1 : -(R - τ ^ 2 * R) < z P) (hzP2 : z P ≤ -(R - τ ^ 2 * R) + hB)
    (hzQ1 : z Q ≤ R - τ ^ 2 * R) (hzQ2 : R - τ ^ 2 * R - hB < z Q)
    (hS : ∀ i, S' (i + 1) - S' i = ps i) (hSb : ∀ i, |S' i| ≤ Bs)
    (hbulk : ∀ i, -R < z i → z (i + 1) < R →
      |eps i - ps i * chordLen R (z i) - mm i * Gd R (z i)| ≤ Kr * |Gd R (z (i + 1)) - Gd R (z i)|)
    (hedge : ∀ i, (z (i + 1) ≤ 0 ∨ 0 ≤ z i) →
      |eps i - ps i * chordLen R (z i)| ≤ Ke * |chordLen R (z (i + 1)) - chordLen R (z i)|)
    (hB1 : ∀ k ≤ Q - P, |∑ j ∈ range k, (hbar - hs (P + j))| ≤ B1)
    (hCW : ∀ j, |mm (P + j) - S' (P + j + 1) * hs (P + j) - Wbar| ≤ CW)
    (hwin : ∀ ℓ, ℓ0 ≤ ℓ → |∑ j ∈ range ℓ, (mm (P + j) - S' (P + j + 1) * hs (P + j) - Wbar)| ≤ ε * ℓ)
    (hm : ((Q - P : ℕ) : ℝ) ≤ 2 * R / hA) :
    |∑ i ∈ range K, eps i| ≤
      (Ke + Bs) * (2 * (2 * (2 / L) * τ * R)) +
      (Kr + Bs * hB) * (2 * ((2 / L) / τ)) +
      3 * ((2 / L) / τ) * (ε * (2 * R / hA) + ℓ0 * CW) +
      |Wbar| * (2 * (2 * (2 / L) * τ * R) + 2 * hB * ((2 / L) / τ) + 3 * B1 * ((2 / L) / τ)) / hbar := by
  have hL := L_pos
  have hBp := hB_pos
  have hAp := hA_pos
  have hτ2 : τ ^ 2 ≤ 1 / 4 := by nlinarith
  have hD0 : 0 < τ ^ 2 * R := by positivity
  have hRD : 3 * hB ≤ R - τ ^ 2 * R := by nlinarith
  have hCW0 : 0 ≤ CW := le_trans (abs_nonneg _) (hCW 0)
  have hB10 : 0 ≤ B1 := le_trans (abs_nonneg _) (hB1 0 (Nat.zero_le _))
  -- abbreviations as plain definitions
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * (2 / L) * τ * R := ⟨_, rfl⟩
  obtain ⟨gB, hgB⟩ : ∃ gB, gB = (2 / L) / τ := ⟨_, rfl⟩
  rw [← hE, ← hgB]
  have hgBp : 0 < gB := by rw [hgB]; positivity
  have hzmono : ∀ i, z i ≤ z (i + 1) := fun i => by linarith [hstep i, hs_pos i]
  have hzmono' : ∀ i j, i ≤ j → z i ≤ z j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hzmono _)
  -- chord facts
  have hg0z : chordLen R (z 0) = 0 :=
    chordLen_eq_zero_of_abs_ge hR.le (by rw [abs_of_neg (by linarith)]; linarith)
  have hgKz : chordLen R (z K) = 0 :=
    chordLen_eq_zero_of_abs_ge hR.le (by rw [abs_of_pos (by linarith)]; linarith)
  have hedgeG : ∀ t, R - τ ^ 2 * R - hB ≤ |t| → chordLen R t ≤ E := by
    intro t ht
    refine le_trans (chordLen_edge_le (R := R) (D := τ ^ 2 * R + hB) hR.le (by linarith) (by linarith)
      (by linarith : R - (τ ^ 2 * R + hB) ≤ |t|)) ?_
    rw [hE]
    have h1 : 2 * R * (τ ^ 2 * R + hB) ≤ (2 * τ * R) ^ 2 := by nlinarith
    have h2 : Real.sqrt (2 * R * (τ ^ 2 * R + hB)) ≤ 2 * τ * R := by
      calc _ ≤ Real.sqrt ((2 * τ * R) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * τ * R := Real.sqrt_sq (by positivity)
    have : 0 ≤ 2 / L := by positivity
    nlinarith
  have hgP : chordLen R (z P) ≤ E := hedgeG _ (by rw [abs_of_neg (by linarith)]; linarith)
  have hgQ : chordLen R (z Q) ≤ E := hedgeG _ (by rw [abs_of_pos (by linarith)]; linarith)
  have hdbound : ∀ i, P ≤ i → i ≤ Q → |Gd R (z i)| ≤ gB := by
    intro i h1 h2
    rw [hgB]
    apply abs_Gd_le hR hτ (by linarith)
    have := hzmono' P i h1; have := hzmono' i Q h2
    rw [abs_le]; constructor <;> linarith
  -- Abel on the `ψ` part
  have habel := abel_S S' (fun i => chordLen R (z i)) K
  simp only [hS, hg0z, hgKz, mul_zero, sub_zero, zero_sub] at habel
  have hAeq : ∑ i ∈ range K, eps i = ∑ i ∈ range K,
      ((eps i - ps i * chordLen R (z i)) - S' (i + 1) * (chordLen R (z (i + 1)) - chordLen R (z i))) := by
    have e1 : ∑ i ∈ range K, eps i = ∑ i ∈ range K, (eps i - ps i * chordLen R (z i)) +
        ∑ i ∈ range K, ps i * chordLen R (z i) := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; ring
    rw [Finset.sum_sub_distrib (f := fun i => eps i - ps i * chordLen R (z i))
      (g := fun i => S' (i + 1) * (chordLen R (z (i + 1)) - chordLen R (z i))), e1, habel]
    ring
  rw [hAeq]
  set T : ℕ → ℝ := fun i =>
    (eps i - ps i * chordLen R (z i)) - S' (i + 1) * (chordLen R (z (i + 1)) - chordLen R (z i)) with hT
  -- left edge
  have hleft : |∑ i ∈ range P, T i| ≤ (Ke + Bs) * E := by
    have hmono : ∀ i < P, chordLen R (z i) ≤ chordLen R (z (i + 1)) := by
      intro i hi
      have := hzmono' (i + 1) P hi
      exact chordLen_mono_neg R (hzmono i) (by linarith)
    have hterm : ∀ i < P, |T i| ≤ (Ke + Bs) * |chordLen R (z (i + 1)) - chordLen R (z i)| := by
      intro i hi
      have h1 : z (i + 1) ≤ 0 := by have := hzmono' (i + 1) P hi; linarith
      have e1 := hedge i (Or.inl h1)
      simp only [hT]
      calc _ ≤ |eps i - ps i * chordLen R (z i)| +
            |S' (i + 1) * (chordLen R (z (i + 1)) - chordLen R (z i))| := abs_sub _ _
        _ ≤ Ke * |chordLen R (z (i + 1)) - chordLen R (z i)| +
            Bs * |chordLen R (z (i + 1)) - chordLen R (z i)| := by
            rw [abs_mul]; gcongr; exact hSb _
        _ = _ := by ring
    have htel := sum_abs_diff_mono (fun i => chordLen R (z i)) P hmono
    calc _ ≤ ∑ i ∈ range P, |T i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range P, (Ke + Bs) * |chordLen R (z (i + 1)) - chordLen R (z i)| :=
          sum_le_sum (fun i hi => hterm i (Finset.mem_range.mp hi))
      _ = (Ke + Bs) * (chordLen R (z P) - chordLen R (z 0)) := by rw [← mul_sum, htel]
      _ ≤ _ := by rw [hg0z, sub_zero]; exact mul_le_mul_of_nonneg_left hgP (by positivity)
  -- right edge
  have hright : |∑ j ∈ range (K - Q), T (Q + j)| ≤ (Ke + Bs) * E := by
    have hanti : ∀ j < K - Q, chordLen R (z (Q + (j + 1))) ≤ chordLen R (z (Q + j)) := by
      intro j _
      have := hzmono' Q (Q + j) (by omega)
      rw [show Q + (j + 1) = (Q + j) + 1 by ring]
      exact chordLen_anti_pos R (by linarith) (hzmono _)
    have hterm : ∀ j < K - Q, |T (Q + j)| ≤
        (Ke + Bs) * |chordLen R (z (Q + (j + 1))) - chordLen R (z (Q + j))| := by
      intro j _
      have h0 : 0 ≤ z (Q + j) := by have := hzmono' Q (Q + j) (by omega); linarith
      have e1 := hedge (Q + j) (Or.inr h0)
      simp only [hT]
      rw [show Q + (j + 1) = (Q + j) + 1 by ring]
      calc _ ≤ |eps (Q + j) - ps (Q + j) * chordLen R (z (Q + j))| +
            |S' (Q + j + 1) * (chordLen R (z (Q + j + 1)) - chordLen R (z (Q + j)))| := abs_sub _ _
        _ ≤ Ke * |chordLen R (z (Q + j + 1)) - chordLen R (z (Q + j))| +
            Bs * |chordLen R (z (Q + j + 1)) - chordLen R (z (Q + j))| := by
            rw [abs_mul]; gcongr; exact hSb _
        _ = _ := by ring
    have htel := sum_abs_diff_anti (fun j => chordLen R (z (Q + j))) (K - Q) hanti
    rw [show Q + (K - Q) = K by omega, hgKz, add_zero] at htel
    calc _ ≤ ∑ j ∈ range (K - Q), |T (Q + j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range (K - Q), (Ke + Bs) * |chordLen R (z (Q + (j + 1))) - chordLen R (z (Q + j))| :=
          sum_le_sum (fun j hj => hterm j (Finset.mem_range.mp hj))
      _ = (Ke + Bs) * (chordLen R (z Q) - 0) := by rw [← mul_sum, htel]
      _ ≤ _ := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left hgQ (by positivity)
  -- bulk
  obtain ⟨m, hm'⟩ : ∃ m, m = Q - P := ⟨_, rfl⟩
  rw [← hm'] at hB1 hm
  have hPm : P + m = Q := by omega
  have hin : ∀ j < m, -R < z (P + j) ∧ z (P + j + 1) < R := by
    intro j hj
    have := hzmono' P (P + j) (by omega); have := hzmono' (P + j + 1) Q (by omega)
    constructor <;> linarith
  have hdanti : ∀ j < m, Gd R (z (P + (j + 1))) ≤ Gd R (z (P + j)) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hin j hj
    rw [show P + (j + 1) = P + j + 1 by ring]
    exact Gd_antitone hR ⟨h1, by linarith [hzmono (P + j)]⟩ ⟨by linarith [hzmono (P + j)], h2⟩ (hzmono _)
  have htelD : ∑ j ∈ range m, |Gd R (z (P + (j + 1))) - Gd R (z (P + j))| =
      Gd R (z P) - Gd R (z Q) := by
    have := sum_abs_diff_anti (fun j => Gd R (z (P + j))) m hdanti
    rw [hPm, add_zero] at this; exact this
  have hDd : Gd R (z P) - Gd R (z Q) ≤ 2 * gB := by
    have h1 := hdbound P le_rfl hPQ; have h2 := hdbound Q hPQ le_rfl
    rw [abs_le] at h1 h2; linarith [h1.1, h1.2, h2.1, h2.2]
  have hbulk_term : ∀ j < m, |T (P + j) - (mm (P + j) - S' (P + j + 1) * hs (P + j)) * Gd R (z (P + j))| ≤
      (Kr + Bs * hB) * |Gd R (z (P + (j + 1))) - Gd R (z (P + j))| := by
    intro j hj
    obtain ⟨h1, h2⟩ := hin j hj
    have eb := hbulk (P + j) h1 h2
    have tb := taylor_block hR h1 h2 (hzmono (P + j)) le_rfl
    rw [hstep] at tb
    rw [show P + (j + 1) = P + j + 1 by ring]
    have hS1 := hSb (P + j + 1)
    have h3 : |S' (P + j + 1) * (chordLen R (z (P + j + 1)) - chordLen R (z (P + j)) -
        hs (P + j) * Gd R (z (P + j)))| ≤ Bs * (hB * |Gd R (z (P + j + 1)) - Gd R (z (P + j))|) := by
      rw [abs_mul]
      exact mul_le_mul hS1 (le_trans tb (mul_le_mul_of_nonneg_right (hs_le _) (abs_nonneg _)))
        (abs_nonneg _) hBs
    have key : T (P + j) - (mm (P + j) - S' (P + j + 1) * hs (P + j)) * Gd R (z (P + j)) =
        (eps (P + j) - ps (P + j) * chordLen R (z (P + j)) - mm (P + j) * Gd R (z (P + j))) -
        S' (P + j + 1) * (chordLen R (z (P + j + 1)) - chordLen R (z (P + j)) -
          hs (P + j) * Gd R (z (P + j))) := by simp only [hT]; ring
    rw [key]
    calc _ ≤ Kr * |Gd R (z (P + j + 1)) - Gd R (z (P + j))| +
          Bs * (hB * |Gd R (z (P + j + 1)) - Gd R (z (P + j))|) := le_trans (abs_sub _ _) (by linarith)
      _ = _ := by ring
  have hcorr : |∑ j ∈ range m, (T (P + j) - (mm (P + j) - S' (P + j + 1) * hs (P + j)) * Gd R (z (P + j)))| ≤
      (Kr + Bs * hB) * (2 * gB) := by
    calc _ ≤ ∑ j ∈ range m, |T (P + j) - (mm (P + j) - S' (P + j + 1) * hs (P + j)) * Gd R (z (P + j))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range m, (Kr + Bs * hB) * |Gd R (z (P + (j + 1))) - Gd R (z (P + j))| :=
          sum_le_sum (fun j hj => hbulk_term j (Finset.mem_range.mp hj))
      _ = (Kr + Bs * hB) * (Gd R (z P) - Gd R (z Q)) := by rw [← mul_sum, htelD]
      _ ≤ _ := mul_le_mul_of_nonneg_left hDd (by positivity)
  -- uniform-mean term
  have hpart := partial_sum_bound (fun j => mm (P + j) - S' (P + j + 1) * hs (P + j) - Wbar) m ℓ0 ε CW
    hε hCW hwin
  have hgmono : ∀ j < m, Gd R (z (P + (j + 1))) ≤ Gd R (z (P + j)) := hdanti
  have hWterm : |∑ j ∈ range m, (mm (P + j) - S' (P + j + 1) * hs (P + j) - Wbar) * Gd R (z (P + j))| ≤
      (ε * m + ℓ0 * CW) * (3 * gB) := by
    refine le_trans (abel_bound _ (fun j => Gd R (z (P + j))) m _ hpart
      (Or.inr hdanti)) ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hPm, add_zero]
    have := hdbound P le_rfl hPQ; have := hdbound Q hPQ le_rfl
    have := abs_sub (Gd R (z Q)) (Gd R (z P))
    linarith
  -- the mean term
  have hsumd : |∑ j ∈ range m, Gd R (z (P + j))| ≤ (2 * E + 2 * hB * gB + 3 * B1 * gB) / hbar := by
    rw [le_div_iff₀ hhbar]
    have htel : ∑ j ∈ range m, (chordLen R (z (P + (j + 1))) - chordLen R (z (P + j))) =
        chordLen R (z Q) - chordLen R (z P) := by
      rw [sum_range_sub (fun j => chordLen R (z (P + j))) m]; simp only [hPm, add_zero]
    have herr : |∑ j ∈ range m, (chordLen R (z (P + (j + 1))) - chordLen R (z (P + j)) -
        hs (P + j) * Gd R (z (P + j)))| ≤ hB * (2 * gB) := by
      calc _ ≤ ∑ j ∈ range m, |chordLen R (z (P + (j + 1))) - chordLen R (z (P + j)) -
            hs (P + j) * Gd R (z (P + j))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ range m, hB * |Gd R (z (P + (j + 1))) - Gd R (z (P + j))| := by
            apply sum_le_sum; intro j hj
            obtain ⟨h1, h2⟩ := hin j (Finset.mem_range.mp hj)
            have tb := taylor_block hR h1 h2 (hzmono (P + j)) le_rfl
            rw [hstep] at tb
            rw [show P + (j + 1) = P + j + 1 by ring]
            exact le_trans tb (mul_le_mul_of_nonneg_right (hs_le _) (abs_nonneg _))
        _ = hB * (Gd R (z P) - Gd R (z Q)) := by rw [← mul_sum, htelD]
        _ ≤ _ := mul_le_mul_of_nonneg_left hDd hBp.le
    have hhb := abel_bound (fun j => hbar - hs (P + j)) (fun j => Gd R (z (P + j))) m B1 hB1
      (Or.inr hdanti)
    rw [hPm, add_zero] at hhb
    have hdP := hdbound P le_rfl hPQ; have hdQ := hdbound Q hPQ le_rfl
    have hab := abs_sub (Gd R (z Q)) (Gd R (z P))
    have hhb' : |∑ j ∈ range m, (hbar - hs (P + j)) * Gd R (z (P + j))| ≤ 3 * B1 * gB := by
      refine le_trans hhb ?_
      have h3 : |Gd R (z Q)| + |Gd R (z Q) - Gd R (z P)| ≤ 3 * gB := by linarith
      calc B1 * (|Gd R (z Q)| + |Gd R (z Q) - Gd R (z P)|) ≤ B1 * (3 * gB) :=
            mul_le_mul_of_nonneg_left h3 hB10
        _ = 3 * B1 * gB := by ring
    have hsplit : (∑ j ∈ range m, Gd R (z (P + j))) * hbar =
        ∑ j ∈ range m, (chordLen R (z (P + (j + 1))) - chordLen R (z (P + j))) -
          ∑ j ∈ range m, (chordLen R (z (P + (j + 1))) - chordLen R (z (P + j)) -
            hs (P + j) * Gd R (z (P + j))) +
          ∑ j ∈ range m, (hbar - hs (P + j)) * Gd R (z (P + j)) := by
      rw [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro j _; ring
    have hgdiff : |chordLen R (z Q) - chordLen R (z P)| ≤ 2 * E := by
      have := chordLen_nonneg R (z P); have := chordLen_nonneg R (z Q)
      rw [abs_le]; constructor <;> linarith
    rw [← abs_of_pos hhbar, ← abs_mul, hsplit, htel]
    calc _ ≤ |chordLen R (z Q) - chordLen R (z P)| +
          |∑ j ∈ range m, (chordLen R (z (P + (j + 1))) - chordLen R (z (P + j)) -
            hs (P + j) * Gd R (z (P + j)))| +
          |∑ j ∈ range m, (hbar - hs (P + j)) * Gd R (z (P + j))| := by
          have := abs_add_le (chordLen R (z Q) - chordLen R (z P) - ∑ j ∈ range m,
            (chordLen R (z (P + (j + 1))) - chordLen R (z (P + j)) - hs (P + j) * Gd R (z (P + j))))
            (∑ j ∈ range m, (hbar - hs (P + j)) * Gd R (z (P + j)))
          have := abs_sub (chordLen R (z Q) - chordLen R (z P)) (∑ j ∈ range m,
            (chordLen R (z (P + (j + 1))) - chordLen R (z (P + j)) - hs (P + j) * Gd R (z (P + j))))
          linarith
      _ ≤ 2 * E + hB * (2 * gB) + 3 * B1 * gB := by linarith
      _ = _ := by ring
  have hsplitW : ∑ j ∈ range m, T (P + j) =
      ∑ j ∈ range m, (mm (P + j) - S' (P + j + 1) * hs (P + j) - Wbar) * Gd R (z (P + j)) +
        Wbar * ∑ j ∈ range m, Gd R (z (P + j)) +
        ∑ j ∈ range m, (T (P + j) - (mm (P + j) - S' (P + j + 1) * hs (P + j)) * Gd R (z (P + j))) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro j _; ring
  have hbulkS : |∑ j ∈ range m, T (P + j)| ≤ (ε * m + ℓ0 * CW) * (3 * gB) +
      |Wbar| * ((2 * E + 2 * hB * gB + 3 * B1 * gB) / hbar) + (Kr + Bs * hB) * (2 * gB) := by
    rw [hsplitW]
    have h2 : |Wbar * ∑ j ∈ range m, Gd R (z (P + j))| ≤
        |Wbar| * ((2 * E + 2 * hB * gB + 3 * B1 * gB) / hbar) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsumd (abs_nonneg _)
    have := abs_add_le (∑ j ∈ range m, (mm (P + j) - S' (P + j + 1) * hs (P + j) - Wbar) * Gd R (z (P + j)) +
      Wbar * ∑ j ∈ range m, Gd R (z (P + j)))
      (∑ j ∈ range m, (T (P + j) - (mm (P + j) - S' (P + j + 1) * hs (P + j)) * Gd R (z (P + j))))
    have := abs_add_le (∑ j ∈ range m, (mm (P + j) - S' (P + j + 1) * hs (P + j) - Wbar) * Gd R (z (P + j)))
      (Wbar * ∑ j ∈ range m, Gd R (z (P + j)))
    linarith
  -- assemble
  have hsplit3 : ∑ i ∈ range K, T i =
      ∑ i ∈ range P, T i + ∑ j ∈ range m, T (P + j) + ∑ j ∈ range (K - Q), T (Q + j) := by
    have e1 : K = P + m + (K - Q) := by omega
    conv_lhs => rw [e1]
    rw [sum_range_add, sum_range_add]
    congr 1
    apply sum_congr rfl; intro j _; congr 1; omega
  rw [hsplit3]
  have hmb : ε * (m : ℝ) ≤ ε * (2 * R / hA) := mul_le_mul_of_nonneg_left hm hε
  have hfin := abs_add_le (∑ i ∈ range P, T i + ∑ j ∈ range m, T (P + j)) (∑ j ∈ range (K - Q), T (Q + j))
  have hfin2 := abs_add_le (∑ i ∈ range P, T i) (∑ j ∈ range m, T (P + j))
  have hW0 : 0 ≤ |Wbar| := abs_nonneg _
  have hlast : (ε * m + ℓ0 * CW) * (3 * gB) ≤ 3 * gB * (ε * (2 * R / hA) + ℓ0 * CW) := by
    calc (ε * m + ℓ0 * CW) * (3 * gB) ≤ (ε * (2 * R / hA) + ℓ0 * CW) * (3 * gB) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have : |Wbar| * ((2 * E + 2 * hB * gB + 3 * B1 * gB) / hbar) =
    |Wbar| * (2 * E + 2 * hB * gB + 3 * B1 * gB) / hbar := by ring
  linarith

end

end TorquatoStillinger
