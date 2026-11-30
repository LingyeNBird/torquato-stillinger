module

public import TorquatoStillinger.NonPisot.CountBounds
public import TorquatoStillinger.Main

@[expose] public section


/-!
# Main theorem: a non-Pisot substitution Σ7 packing that is not hyperuniform

`X = Sigma7Packing omegaSub`, where `omegaSub` follows the fixed point of the non-Pisot
substitution `a ↦ abbbb, b ↦ a` (`λ₂ = (1 - √17)/2`, `|λ₂| > 1`). Then `X` is infinite,
non-overlapping, uniformly saturated and strictly jammed (by the universal family theorem), and
for every even `j ≥ 20`, `R_j = 60 λ₁^j`, every `μ`, and all large `M`,

  `boxSpatialVar X M R_j μ ≥ (18 λ₂^j λ₁^j / L)² / 50000`,

which is `≳ R_j² · λ₂^{2j} = R_j^{2 + 2β}` up to constants (`β = ln|λ₂| / ln λ₁`).
In particular `X` is **not** hyperuniform.
-/

namespace TorquatoStillinger

open MeasureTheory Filter

noncomputable section

/-- Gap constant `A_j = 18 λ₂^j λ₁^j / L`. -/
def gapA (j : ℕ) : ℝ := 18 * lam2 ^ j * lam1 ^ j / L

lemma lam2_pow_ge (j : ℕ) (hj : 20 ≤ j) (heven : Even j) : 7000 ≤ lam2 ^ j := by
  rw [← heven.neg_pow]
  have h1 : (15615 : ℝ) / 10000 ≤ -lam2 := by linarith [negl2_b.1]
  calc (7000 : ℝ) ≤ (15615 / 10000) ^ 20 := by norm_num
    _ ≤ (15615 / 10000) ^ j := pow_le_pow_right₀ (by norm_num) hj
    _ ≤ (-lam2) ^ j := pow_le_pow_left₀ (by norm_num) h1 j

lemma lam1_pow_ge_one (j : ℕ) : 1 ≤ lam1 ^ j := one_le_pow₀ (by linarith [lam1_b.1])

lemma L_bounds' : (26 : ℝ) / 10 < L ∧ L < 265 / 100 := by
  unfold L; constructor <;> linarith [s7_bounds.1, s7_bounds.2]

/-- Error term is at most half the gap. -/
lemma error_le_half_gap (j : ℕ) (hj : 20 ≤ j) (heven : Even j) :
    39 * (2 * chordLen (60 * lam1 ^ j) 0) + 18 * (2 * (60 * lam1 ^ j) / hA + 2) ≤ gapA j := by
  have hl1 := lam1_pow_ge_one j
  have hl2 := lam2_pow_ge j hj heven
  have hL := L_bounds'
  have hA' := hA_gt
  rw [chordLen_zero _ (by positivity)]
  unfold gapA
  have hLpos : 0 < L := L_pos
  have hApos : 0 < hA := hA_pos
  have e1 : 39 * (2 * (2 * (60 * lam1 ^ j) / L)) = 9360 * lam1 ^ j / L := by ring
  have e2 : 18 * (2 * (60 * lam1 ^ j) / hA + 2) = 2160 * lam1 ^ j / hA + 36 := by ring
  rw [e1, e2]
  have t1 : 9360 * lam1 ^ j / L ≤ 9360 * lam1 ^ j / (26 / 10) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt hL.1)
  have t2 : 2160 * lam1 ^ j / hA ≤ 2160 * lam1 ^ j / (447 / 100) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt hA')
  have t3 : 18 * 7000 * lam1 ^ j / (265 / 100) ≤ 18 * lam2 ^ j * lam1 ^ j / L := by
    rw [div_le_div_iff₀ (by norm_num) hLpos]
    have : 0 ≤ lam1 ^ j := le_trans zero_le_one hl1
    nlinarith
  nlinarith

/-- Plus strips: count at least `C(R) + A_j`. -/
theorem count_plus (j : ℕ) (hj : 20 ≤ j) (heven : Even j) (q : ℕ) (δ : ℝ) (hδ : |δ| ≤ 1 / 20) (x : Vec2)
    (hx : x.2 = blockBaseY omegaSub (sj j (tq 8 q) : ℤ) + lam1 ^ j * (1471 / 20 + δ)) :
    CR (60 * lam1 ^ j) + gapA j ≤ (ballCount (Sigma7Packing omegaSub) x (60 * lam1 ^ j) : ℝ) := by
  have hw := occ_letter wPlus 8 wPlus_in wPlus_fit q
  have hδ' := abs_le.mp hδ
  have hp := wsum_pLen_wPlus
  have h := count_on_window j hj heven (tq 8 q) wPlus hw wsum_qLen_wPlus (1471 / 20) δ x hx
    (by linarith) (by linarith)
  have hc := certPlus ((lam2 / lam1) ^ j) δ (le_trans (eps_small j hj) (by norm_num)) hδ
  have hl1 : 0 < lam1 ^ j := pow_pos lam1_pos j
  have hl2 := lam2_pow_pos j heven
  have hmain : lam2 ^ j * (lam1 ^ j * ((2 / L) * (60 * (2 * Ktilde + 3 / 10)))) ≤
      lam2 ^ j * (lam1 ^ j * MTn 60 (1471 / 20) wPlus 0 0 ((lam2 / lam1) ^ j) δ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (le_of_lt hl1)) (le_of_lt hl2)
  have herr := error_le_half_gap j hj heven
  have hF0 : chordLen (60 * lam1 ^ j) 0 = 2 * (60 * lam1 ^ j) / L := chordLen_zero _ (by positivity)
  have hcancel : lam2 ^ j * (lam1 ^ j * ((2 / L) * (60 * (2 * Ktilde + 3 / 10)))) -
      lam2 ^ j * Ktilde * (2 * chordLen (60 * lam1 ^ j) 0) = 2 * gapA j := by
    rw [hF0]; unfold gapA; field_simp; ring
  have := (abs_le.mp h).1
  linarith

/-- Minus strips: count at most `C(R) - A_j`. -/
theorem count_minus (j : ℕ) (hj : 20 ≤ j) (heven : Even j) (q : ℕ) (δ : ℝ) (hδ : |δ| ≤ 1 / 20) (x : Vec2)
    (hx : x.2 = blockBaseY omegaSub (sj j (tq 31 q) : ℤ) + lam1 ^ j * (327 / 5 + δ)) :
    (ballCount (Sigma7Packing omegaSub) x (60 * lam1 ^ j) : ℝ) ≤ CR (60 * lam1 ^ j) - gapA j := by
  have hw := occ_letter wMinus 31 wMinus_in wMinus_fit q
  have hδ' := abs_le.mp hδ
  have hp := wsum_pLen_wMinus
  have h := count_on_window j hj heven (tq 31 q) wMinus hw wsum_qLen_wMinus (327 / 5) δ x hx
    (by linarith) (by linarith)
  have hc := certMinus ((lam2 / lam1) ^ j) δ (le_trans (eps_small j hj) (by norm_num)) hδ
  have hl1 : 0 < lam1 ^ j := pow_pos lam1_pos j
  have hl2 := lam2_pow_pos j heven
  have hmain : lam2 ^ j * (lam1 ^ j * MTn 60 (327 / 5) wMinus 0 0 ((lam2 / lam1) ^ j) δ) ≤
      lam2 ^ j * (lam1 ^ j * -((2 / L) * (60 * (2 * Ktilde + 3 / 10)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (le_of_lt hl1)) (le_of_lt hl2)
  have herr := error_le_half_gap j hj heven
  have hF0 : chordLen (60 * lam1 ^ j) 0 = 2 * (60 * lam1 ^ j) / L := chordLen_zero _ (by positivity)
  have hcancel : lam2 ^ j * (lam1 ^ j * -((2 / L) * (60 * (2 * Ktilde + 3 / 10)))) +
      lam2 ^ j * Ktilde * (2 * chordLen (60 * lam1 ^ j) 0) = -(2 * gapA j) := by
    rw [hF0]; unfold gapA; field_simp; ring
  have := (abs_le.mp h).2
  linarith

/-! ### Strip integration -/

lemma strip_bound (ω : ℤ → Bool) (M R μ : ℝ) (hM : 0 < M) (hR : 0 ≤ R) (Q : ℕ) (a b : ℕ → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hab : ∀ q < Q, a q ≤ b q ∧ 0 ≤ a q ∧ b q ≤ M)
    (hdisj : ∀ q r, q < r → r < Q → b q < a r)
    (hlow : ∀ q < Q, ∀ x : Vec2, x ∈ Set.Icc (-M) M ×ˢ Set.Icc (a q) (b q) →
      c ≤ ((ballCount (Sigma7Packing ω) x R : ℝ) - μ) ^ 2) :
    c * (∑ q ∈ Finset.range Q, (b q - a q)) / (2 * M) ≤ boxSpatialVar (Sigma7Packing ω) M R μ := by
  set Qs : Set Vec2 := Set.Icc (-M) M ×ˢ Set.Icc (-M) M
  have hQ_int := integrableOn_ballCount_sub_sq ω M R μ (le_of_lt hM) hR
  set f : Vec2 → ℝ := fun x => ((ballCount (Sigma7Packing ω) x R : ℝ) - μ) ^ 2
  set E : Set Vec2 := ⋃ q ∈ Finset.range Q, (Set.Icc (-M) M ×ˢ Set.Icc (a q) (b q))
  have hE_sub : E ⊆ Qs := by
    intro x hx
    simp only [E, Set.mem_iUnion, Set.mem_prod, Set.mem_Icc, Finset.mem_range] at hx
    rcases hx with ⟨q, hq, hx1, hx2⟩
    have := hab q hq
    exact ⟨hx1, ⟨by linarith [hx2.1], by linarith [hx2.2]⟩⟩
  have hE_meas : MeasurableSet E :=
    MeasurableSet.biUnion (Set.to_countable _) (fun _ _ => measurableSet_Icc.prod measurableSet_Icc)
  have hE_disj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ)
      (fun q => Set.Icc (-M) M ×ˢ Set.Icc (a q) (b q)) := by
    intro q hq r hr hqr
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x1, x2⟩ hxq hxr
    simp only [Set.mem_prod, Set.mem_Icc] at hxq hxr
    simp only [Finset.coe_range, Set.mem_Iio] at hq hr
    rcases lt_or_gt_of_ne hqr with hlt | hgt
    · linarith [hdisj q r hlt hr, hxq.2.2, hxr.2.1]
    · linarith [hdisj r q hgt hq, hxr.2.2, hxq.2.1]
  have hE_vol : volume E = ENNReal.ofReal ((2 * M) * ∑ q ∈ Finset.range Q, (b q - a q)) := by
    unfold E
    rw [measure_biUnion_finset hE_disj (fun _ _ => measurableSet_Icc.prod measurableSet_Icc)]
    have hterm : ∀ q ∈ Finset.range Q,
        volume (Set.Icc (-M) M ×ˢ Set.Icc (a q) (b q)) = ENNReal.ofReal ((2 * M) * (b q - a q)) := by
      intro q _
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      rw [show M - -M = 2 * M by ring, ← ENNReal.ofReal_mul (by linarith)]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun q hq =>
      mul_nonneg (by linarith) (by linarith [(hab q (Finset.mem_range.mp hq)).1])), Finset.mul_sum]
  have hint_ge : c * ((2 * M) * ∑ q ∈ Finset.range Q, (b q - a q)) ≤ ∫ x in Qs, f x := by
    have h1 : ∫ x in E, f x ≤ ∫ x in Qs, f x :=
      setIntegral_mono_set hQ_int (ae_of_all _ (fun x => sq_nonneg _)) (Eventually.of_forall hE_sub)
    have h2 : ∫ _x in E, c ≤ ∫ x in E, f x := by
      apply setIntegral_mono_on (integrableOn_const (by rw [hE_vol]; exact ENNReal.ofReal_lt_top.ne))
        (hQ_int.mono_set hE_sub) hE_meas
      intro x hx
      simp only [E, Set.mem_iUnion, Finset.mem_range] at hx
      rcases hx with ⟨q, hq, hxq⟩
      exact hlow q hq x hxq
    rw [setIntegral_const, smul_eq_mul, measureReal_def, hE_vol,
        ENNReal.toReal_ofReal (mul_nonneg (by linarith)
          (Finset.sum_nonneg (fun q hq => by linarith [(hab q (Finset.mem_range.mp hq)).1])))] at h2
    linarith
  unfold boxSpatialVar
  have h2M : 0 < 2 * M := by linarith
  rw [show c * (∑ q ∈ Finset.range Q, (b q - a q)) / (2 * M) =
      (1 / (2 * M) ^ 2) * (c * ((2 * M) * ∑ q ∈ Finset.range Q, (b q - a q))) by field_simp]
  exact mul_le_mul_of_nonneg_left hint_ge (by positivity)

/-! ### Strip families -/

lemma tq_mono (o : ℕ) (w : List Bool) (hfit : ∀ x : Bool, o + w.length ≤ (substN 5 [x]).length)
    {q r : ℕ} (h : q < r) : tq o q + w.length ≤ tq o r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · have := ih h'; have := tq_succ_ge w o hfit r; unfold tq at *; omega
    · subst h'; exact tq_succ_ge w o hfit q

lemma ellLen_sum_le (j : ℕ) (hj : 20 ≤ j) : ellLen j false + ellLen j true ≤ 13 * lam1 ^ j := by
  rw [ellLen_eq, ellLen_eq]
  have hl1 : 0 < lam1 ^ j := pow_pos lam1_pos j
  have hε := eps_small j hj
  have e : lam2 ^ j * qLen false + lam2 ^ j * qLen true =
      lam1 ^ j * ((lam2 / lam1) ^ j * (qLen false + qLen true)) := by rw [div_pow]; field_simp
  have hq : |(lam2 / lam1) ^ j * (qLen false + qLen true)| ≤ 1 / 10 ^ 4 * 8 := by
    rw [abs_mul]
    exact mul_le_mul hε (le_trans (abs_add_le _ _) (by linarith [qLen_false_abs, qLen_true_abs]))
      (abs_nonneg _) (by norm_num)
  have := (abs_le.mp hq).2
  have hpa := pLen_false_b; have hpb := pLen_true_b
  nlinarith

/-- **Quantitative non-hyperuniformity.** -/
theorem omegaSub_variance_lower_bound (j : ℕ) (hj : 20 ≤ j) (heven : Even j) (μ : ℝ) :
    ∃ M₀ : ℝ, ∀ M ≥ M₀,
      gapA j ^ 2 / 50000 ≤ boxSpatialVar (Sigma7Packing omegaSub) M (60 * lam1 ^ j) μ := by
  set R := 60 * lam1 ^ j
  have hl1 : 0 < lam1 ^ j := pow_pos lam1_pos j
  have hl1' := lam1_pow_ge_one j
  have hR : 0 ≤ R := by positivity
  have hgap : 0 < gapA j := by
    unfold gapA; have := lam2_pow_pos j heven; have := L_pos; positivity
  have hsum := ellLen_sum_le j hj
  refine ⟨10 ^ 5 * lam1 ^ j, fun M hM => ?_⟩
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  set Qm : ℕ := ⌊M / (2353 * lam1 ^ j)⌋₊ - 1
  have hQfl : (⌊M / (2353 * lam1 ^ j)⌋₊ : ℝ) ≤ M / (2353 * lam1 ^ j) := Nat.floor_le (by positivity)
  have hQfl' : M / (2353 * lam1 ^ j) < (⌊M / (2353 * lam1 ^ j)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQ1 : 1 ≤ ⌊M / (2353 * lam1 ^ j)⌋₊ := by
    apply Nat.le_floor; rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith
  have hQm : (Qm : ℝ) = (⌊M / (2353 * lam1 ^ j)⌋₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hQ1]; simp
  -- generic strip construction for a word occurrence family
  have hstrip_pos : ∀ (o : ℕ) (w : List Bool) (y0 : ℝ),
      (∀ x : Bool, o + w.length ≤ (substN 5 [x]).length) → o ≤ 181 →
      (∀ q, ∀ l < w.length, uSeq (tq o q + l) = w.getD l false) →
      (y0 + 1 / 20 + 1 / 100 < wsum pLen w) → |wsum qLen w| ≤ 100 → 1 ≤ y0 → y0 ≤ 74 →
      (∀ q < Qm, 0 ≤ blockBaseY omegaSub (sj j (tq o q) : ℤ) + lam1 ^ j * (y0 - 1 / 20) ∧
        blockBaseY omegaSub (sj j (tq o q) : ℤ) + lam1 ^ j * (y0 + 1 / 20) ≤ M) ∧
      (∀ q r, q < r → r < Qm → blockBaseY omegaSub (sj j (tq o q) : ℤ) + lam1 ^ j * (y0 + 1 / 20) <
        blockBaseY omegaSub (sj j (tq o r) : ℤ) + lam1 ^ j * (y0 - 1 / 20)) := by
    intro o w y0 hfit ho hocc hpw hqw hy1 hy2
    constructor
    · intro q hq
      constructor
      · have := Y_sj_nonneg j (tq o q); nlinarith
      · have hY := Y_sj_le j (tq o q)
        have ht := tq_le o ho q
        have ht' : ((tq o q : ℕ) : ℝ) ≤ 181 * ((q : ℝ) + 1) := by exact_mod_cast ht
        have hq' : (q : ℝ) + 2 ≤ M / (2353 * lam1 ^ j) := by
          have : (q : ℝ) + 1 ≤ Qm := by exact_mod_cast hq
          linarith
        rw [le_div_iff₀ (by positivity)] at hq'
        have hsum0 : 0 ≤ ellLen j false + ellLen j true := by
          linarith [ellLen_nonneg j false, ellLen_nonneg j true]
        have h1 : ((tq o q : ℕ) : ℝ) * (ellLen j false + ellLen j true) ≤
            181 * ((q : ℝ) + 1) * (13 * lam1 ^ j) :=
          mul_le_mul ht' hsum hsum0 (by positivity)
        nlinarith
    · intro q r hqr _
      have hmono := tq_mono o w hfit hqr
      have hs := sj_mono j hmono
      have hadd := sj_add j (tq o q) w (hocc q)
      have hend := Y_occ_end j (tq o q) w (hocc q)
      have hY : blockBaseY omegaSub ((sj j (tq o q) : ℤ) + (substN j w).length) ≤
          blockBaseY omegaSub (sj j (tq o r) : ℤ) := blockBaseY_mono _ (by rw [hadd] at hs; push_cast; omega)
      have hqterm : |lam2 ^ j * wsum qLen w| ≤ lam1 ^ j * (1 / 100) := by
        have e : lam2 ^ j * wsum qLen w = lam1 ^ j * ((lam2 / lam1) ^ j * wsum qLen w) := by
          rw [div_pow]; field_simp
        rw [e, abs_mul, abs_of_pos hl1, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hl1)
        calc |(lam2 / lam1) ^ j| * |wsum qLen w| ≤ (1 / 10 ^ 4) * 100 :=
              mul_le_mul (eps_small j hj) hqw (abs_nonneg _) (by norm_num)
          _ = 1 / 100 := by norm_num
      have := (abs_le.mp hqterm).1
      have hp : lam1 ^ j * (y0 + 1 / 20 + 1 / 100) < lam1 ^ j * wsum pLen w :=
        mul_lt_mul_of_pos_left hpw hl1
      have : 0 ≤ lam1 ^ j * (y0 - 1 / 20) := by nlinarith
      linarith
  have hlen : (Qm : ℝ) * (lam1 ^ j / 10) / (2 * M) ≥ 1 / 50000 := by
    rw [ge_iff_le, le_div_iff₀ (by linarith), hQm]
    have : M / (2353 * lam1 ^ j) - 1 ≤ (⌊M / (2353 * lam1 ^ j)⌋₊ : ℝ) := by linarith
    have h2 : (M / (2353 * lam1 ^ j) - 2) * (lam1 ^ j / 10) ≤
        ((⌊M / (2353 * lam1 ^ j)⌋₊ : ℝ) - 1) * (lam1 ^ j / 10) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : (M / (2353 * lam1 ^ j) - 2) * (lam1 ^ j / 10) = M / 23530 - lam1 ^ j / 5 := by
      field_simp; ring
    nlinarith
  by_cases hμ : μ ≤ CR R
  · -- plus strips
    obtain ⟨hin, hdis⟩ := hstrip_pos 8 wPlus (1471 / 20) wPlus_fit (by norm_num)
      (fun q => occ_letter wPlus 8 wPlus_in wPlus_fit q)
      (by linarith [wsum_pLen_wPlus.1]) wsum_qLen_wPlus (by norm_num) (by norm_num)
    have hb := strip_bound omegaSub M R μ hMpos hR Qm
      (fun q => blockBaseY omegaSub (sj j (tq 8 q) : ℤ) + lam1 ^ j * (1471 / 20 - 1 / 20))
      (fun q => blockBaseY omegaSub (sj j (tq 8 q) : ℤ) + lam1 ^ j * (1471 / 20 + 1 / 20))
      (gapA j ^ 2) (sq_nonneg _)
      (fun q hq => ⟨by nlinarith, (hin q hq).1, (hin q hq).2⟩) (fun q r h1 h2 => hdis q r h1 h2)
      (fun q hq x hx => by
        simp only [Set.mem_prod, Set.mem_Icc] at hx
        set δ := (x.2 - blockBaseY omegaSub (sj j (tq 8 q) : ℤ)) / lam1 ^ j - 1471 / 20
        have hxd : x.2 = blockBaseY omegaSub (sj j (tq 8 q) : ℤ) + lam1 ^ j * (1471 / 20 + δ) := by
          simp only [δ]; field_simp; ring
        have hδ : |δ| ≤ 1 / 20 := by
          rw [abs_le]; simp only [δ]
          constructor
          · rw [le_sub_iff_add_le, le_div_iff₀ hl1]; nlinarith [hx.2.1]
          · rw [sub_le_iff_le_add, div_le_iff₀ hl1]; nlinarith [hx.2.2]
        have hc := count_plus j hj heven q δ hδ x hxd
        have : gapA j ≤ (ballCount (Sigma7Packing omegaSub) x R : ℝ) - μ := by linarith
        nlinarith)
    have hsumL : ∑ q ∈ Finset.range Qm,
        ((blockBaseY omegaSub (sj j (tq 8 q) : ℤ) + lam1 ^ j * (1471 / 20 + 1 / 20)) -
          (blockBaseY omegaSub (sj j (tq 8 q) : ℤ) + lam1 ^ j * (1471 / 20 - 1 / 20))) =
        (Qm : ℝ) * (lam1 ^ j / 10) := by
      rw [Finset.sum_congr rfl (fun q _ => show _ = lam1 ^ j / 10 by ring), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    rw [hsumL] at hb
    have : gapA j ^ 2 / 50000 ≤ gapA j ^ 2 * ((Qm : ℝ) * (lam1 ^ j / 10)) / (2 * M) := by
      rw [mul_div_assoc]
      have := sq_nonneg (gapA j)
      nlinarith
    linarith
  · -- minus strips
    push Not at hμ
    obtain ⟨hin, hdis⟩ := hstrip_pos 31 wMinus (327 / 5) wMinus_fit (by norm_num)
      (fun q => occ_letter wMinus 31 wMinus_in wMinus_fit q)
      (by linarith [wsum_pLen_wMinus.1]) wsum_qLen_wMinus (by norm_num) (by norm_num)
    have hb := strip_bound omegaSub M R μ hMpos hR Qm
      (fun q => blockBaseY omegaSub (sj j (tq 31 q) : ℤ) + lam1 ^ j * (327 / 5 - 1 / 20))
      (fun q => blockBaseY omegaSub (sj j (tq 31 q) : ℤ) + lam1 ^ j * (327 / 5 + 1 / 20))
      (gapA j ^ 2) (sq_nonneg _)
      (fun q hq => ⟨by nlinarith, (hin q hq).1, (hin q hq).2⟩) (fun q r h1 h2 => hdis q r h1 h2)
      (fun q hq x hx => by
        simp only [Set.mem_prod, Set.mem_Icc] at hx
        set δ := (x.2 - blockBaseY omegaSub (sj j (tq 31 q) : ℤ)) / lam1 ^ j - 327 / 5
        have hxd : x.2 = blockBaseY omegaSub (sj j (tq 31 q) : ℤ) + lam1 ^ j * (327 / 5 + δ) := by
          simp only [δ]; field_simp; ring
        have hδ : |δ| ≤ 1 / 20 := by
          rw [abs_le]; simp only [δ]
          constructor
          · rw [le_sub_iff_add_le, le_div_iff₀ hl1]; nlinarith [hx.2.1]
          · rw [sub_le_iff_le_add, div_le_iff₀ hl1]; nlinarith [hx.2.2]
        have hc := count_minus j hj heven q δ hδ x hxd
        have : gapA j ≤ μ - (ballCount (Sigma7Packing omegaSub) x R : ℝ) := by linarith
        nlinarith)
    have hsumL : ∑ q ∈ Finset.range Qm,
        ((blockBaseY omegaSub (sj j (tq 31 q) : ℤ) + lam1 ^ j * (327 / 5 + 1 / 20)) -
          (blockBaseY omegaSub (sj j (tq 31 q) : ℤ) + lam1 ^ j * (327 / 5 - 1 / 20))) =
        (Qm : ℝ) * (lam1 ^ j / 10) := by
      rw [Finset.sum_congr rfl (fun q _ => show _ = lam1 ^ j / 10 by ring), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    rw [hsumL] at hb
    have : gapA j ^ 2 / 50000 ≤ gapA j ^ 2 * ((Qm : ℝ) * (lam1 ^ j / 10)) / (2 * M) := by
      rw [mul_div_assoc]
      have := sq_nonneg (gapA j)
      nlinarith
    linarith

/-- **Non-hyperuniformity** of the non-Pisot substitution packing. -/
theorem omegaSub_not_hyperuniform : ¬ IsHyperuniformDeterministic (Sigma7Packing omegaSub) := by
  rintro ⟨μ, hμ⟩
  obtain ⟨R₀, hR₀⟩ := hμ 1 one_pos
  -- choose an even `j ≥ 20` with `60 λ₁^j ≥ R₀`
  have hlam1 : 1 < lam1 := by linarith [lam1_b.1]
  obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hlam1).eventually_ge_atTop (max R₀ 1) |>.exists_forall_of_atTop
  set j := 2 * (k + 10)
  have hj : 20 ≤ j := by omega
  have heven : Even j := ⟨k + 10, by omega⟩
  have hjk : k ≤ j := by omega
  have hRj : R₀ ≤ 60 * lam1 ^ j := by
    have := hk j hjk
    have h1 : 1 ≤ lam1 ^ j := lam1_pow_ge_one j
    nlinarith [le_max_left R₀ 1]
  obtain ⟨M₀, hM₀⟩ := omegaSub_variance_lower_bound j hj heven (μ (60 * lam1 ^ j))
  obtain ⟨M, hM, hle⟩ := hR₀ (60 * lam1 ^ j) hRj M₀
  have hge := hM₀ M hM
  -- gapA j ^ 2 / 50000 > (60 λ₁^j)^2
  have hl2 := lam2_pow_ge j hj heven
  have hl1 : 0 < lam1 ^ j := pow_pos lam1_pos j
  have hL := L_bounds'
  have hgap : 18 * 7000 * lam1 ^ j / (265 / 100) ≤ gapA j := by
    unfold gapA
    rw [div_le_div_iff₀ (by norm_num) L_pos]
    nlinarith
  have hbig : 1 * (60 * lam1 ^ j) ^ 2 < gapA j ^ 2 / 50000 := by
    have h0 : 0 ≤ 18 * 7000 * lam1 ^ j / (265 / 100) := by positivity
    have : (18 * 7000 * lam1 ^ j / (265 / 100)) ^ 2 ≤ gapA j ^ 2 := pow_le_pow_left₀ h0 hgap 2
    have : 1 * (60 * lam1 ^ j) ^ 2 < (18 * 7000 * lam1 ^ j / (265 / 100)) ^ 2 / 50000 := by
      have hpos : 0 < lam1 ^ j ^ 1 := by simpa using hl1
      nlinarith [sq_nonneg (lam1 ^ j)]
    linarith
  linarith

/-- **Headline theorem (non-Pisot substitution counterexample).** `Sigma7Packing omegaSub`
is an infinite, valid, uniformly saturated, strictly jammed packing of unit-diameter disks whose
slab sequence is the non-Pisot substitution fixed point `a ↦ abbbb, b ↦ a`, and it is not
hyperuniform; quantitatively, its spatial number variance at `R_j = 60 λ₁^j` is at least
`(18 λ₂^j λ₁^j / L)² / 50000` for every even `j ≥ 20`. -/
theorem disproof_nonPisot_substitution :
    (Sigma7Packing omegaSub).Infinite ∧
    IsSpherePacking (Sigma7Packing omegaSub) ∧
    IsUniformlySaturated (Sigma7Packing omegaSub) ∧
    IsStrictlyJammed (Sigma7Packing omegaSub) ∧
    (∀ n : ℕ, omegaSub n = uSeq n) ∧
    (∀ j : ℕ, 20 ≤ j → Even j → ∀ μ : ℝ, ∃ M₀ : ℝ, ∀ M ≥ M₀,
      (18 * lam2 ^ j * lam1 ^ j / L) ^ 2 / 50000 ≤
        boxSpatialVar (Sigma7Packing omegaSub) M (60 * lam1 ^ j) μ) ∧
    ¬ IsHyperuniformDeterministic (Sigma7Packing omegaSub) := by
  obtain ⟨h1, h2, h3, _, h5⟩ := sigma7_family_strictlyJammed_and_saturated omegaSub
  exact ⟨h1, h2, h3, h5, omegaSub_nat, fun j hj he μ => omegaSub_variance_lower_bound j hj he μ,
    omegaSub_not_hyperuniform⟩

end

end TorquatoStillinger
