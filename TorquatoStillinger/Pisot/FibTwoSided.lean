module

public import TorquatoStillinger.Pisot.FibSubst

@[expose] public section


/-!
# The two-sided Fibonacci order and its hyperuniformity

* `omegaF`: the two-sided `σ²`-fixed point `… σ^{2K}(b) . σ^{2K}(a) …` of `a ↦ ab, b ↦ a`;
* `SF`: the primitive of `ψ_F ∘ ω_F` with `SF 0 = 0`;
* **(B)** `|SF| ≤ 2P + B_pre`;
* **(U)** uniform Cesàro mean `S̄`, from supertile decomposition (`tiles_window`) and the
  geometric convergence of the supertile averages;
* `fibonacci_hyperuniform`: `Sigma7Packing omegaF` is hyperuniform.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

/-! ### Two-sided primitive -/

def primZ (u : ℤ → ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then ∑ i ∈ range n.toNat, u i else -∑ i ∈ range (-n).toNat, u (n + i)

lemma primZ_zero (u : ℤ → ℝ) : primZ u 0 = 0 := by simp [primZ]

lemma primZ_succ (u : ℤ → ℝ) (n : ℤ) : primZ u (n + 1) = primZ u n + u n := by
  unfold primZ
  rcases le_or_gt 0 n with h | h
  · rw [if_pos (by omega), if_pos h, show (n + 1).toNat = n.toNat + 1 by omega, sum_range_succ]
    congr 2; omega
  · rcases eq_or_lt_of_le (show n + 1 ≤ 0 by omega) with h1 | h1
    · rw [h1, if_pos le_rfl, if_neg (by omega), show (-n).toNat = 1 by omega]
      simp
    · rw [if_neg (by omega), if_neg (by omega), show (-n).toNat = (-(n + 1)).toNat + 1 by omega,
        sum_range_succ']
      simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero]
      have : ∀ i : ℕ, n + ((i : ℤ) + 1) = n + 1 + i := fun i => by ring
      simp only [this]; ring

/-! ### One-sided fixed point -/

lemma fsubN_false_prefix (j : ℕ) : fsubN j [false] <+: fsubN (j + 1) [false] := by
  rw [fsubN_succ_false]; exact List.prefix_append _ _

lemma fsubN_false_prefix_le {j k : ℕ} (h : j ≤ k) : fsubN j [false] <+: fsubN k [false] := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (fsubN_false_prefix _)

def uF (n : ℕ) : Bool := (fsubN (n + 1) [false]).getD n false

lemma uF_eq_getD (k n : ℕ) (hn : n < (fsubN k [false]).length) :
    uF n = (fsubN k [false]).getD n false := by
  unfold uF
  have hn' : n < (fsubN (n + 1) [false]).length := by
    have := fl_false_ge (n + 1); unfold fl at this; omega
  rcases le_total (n + 1) k with h | h
  · obtain ⟨t, ht⟩ := fsubN_false_prefix_le h
    rw [← ht, List.getD_append _ _ _ _ hn']
  · obtain ⟨t, ht⟩ := fsubN_false_prefix_le h
    rw [← ht, List.getD_append _ _ _ _ hn]

/-! ### Left half -/

lemma fsubN_two_true : fsubN 2 [true] = [false, true] := by decide

lemma fsubN_true_suffix (k : ℕ) : fsubN (2 * k) [true] <:+ fsubN (2 * (k + 1)) [true] := by
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, fsubN_add, fsubN_two_true,
    show ([false, true] : List Bool) = [false] ++ [true] from rfl, fsubN_append]
  exact List.suffix_append _ _

lemma fsubN_true_suffix_le {k K : ℕ} (h : k ≤ K) : fsubN (2 * k) [true] <:+ fsubN (2 * K) [true] := by
  induction h with
  | refl => exact List.suffix_refl _
  | step _ ih => exact ih.trans (fsubN_true_suffix _)

lemma fl_true_ge (j : ℕ) : j ≤ fl j true := by
  cases j with
  | zero => simp
  | succ j => rw [fl_succ_true]; have := fl_false_ge j; omega

def vF (n : ℕ) : Bool := ((fsubN (2 * (n + 1)) [true]).reverse).getD n false

lemma vF_eq_getD (K n : ℕ) (hn : n < fl (2 * K) true) :
    vF n = (fsubN (2 * K) [true]).reverse.getD n false := by
  unfold vF
  have hn' : n < (fsubN (2 * (n + 1)) [true]).length := by
    have := fl_true_ge (2 * (n + 1)); unfold fl at this; omega
  have key : ∀ {k k' : ℕ}, k ≤ k' → n < (fsubN (2 * k) [true]).length →
      (fsubN (2 * k) [true]).reverse.getD n false = (fsubN (2 * k') [true]).reverse.getD n false := by
    intro k k' hk hnk
    obtain ⟨t, ht⟩ := fsubN_true_suffix_le hk
    rw [← ht, List.reverse_append, List.getD_append _ _ _ _ (by rw [List.length_reverse]; exact hnk)]
  rcases le_total (n + 1) K with h | h
  · exact key h hn'
  · exact (key h hn).symm

/-- **The two-sided Fibonacci order.** -/
def omegaF (n : ℤ) : Bool := if 0 ≤ n then uF n.toNat else vF (-n - 1).toNat

def WKF (K : ℕ) : List Bool := fsubN (2 * K) [true, false]

lemma WKF_eq (K : ℕ) : WKF K = fsubN (2 * K) [true] ++ fsubN (2 * K) [false] := fsubN_cons _ _ _

lemma WKF_length (K : ℕ) : (WKF K).length = fl (2 * K) true + fl (2 * K) false := by
  rw [WKF_eq, List.length_append]; rfl

lemma omegaF_eq_WK (K : ℕ) (z : ℤ) (hz1 : -(fl (2 * K) true : ℤ) ≤ z) (hz2 : z < fl (2 * K) false) :
    omegaF z = (WKF K).getD (z + fl (2 * K) true).toNat false := by
  rw [WKF_eq]
  have hb : (fsubN (2 * K) [true]).length = fl (2 * K) true := rfl
  unfold omegaF
  split_ifs with h0
  · have hlt : z.toNat < fl (2 * K) false := by omega
    rw [show (z + fl (2 * K) true).toNat = (fsubN (2 * K) [true]).length + z.toNat by omega,
      List.getD_append_right _ _ _ ((fsubN (2 * K) [true]).length + z.toNat) (by omega),
      Nat.add_sub_cancel_left]
    exact uF_eq_getD _ _ hlt
  · have hlt : (-z - 1).toNat < fl (2 * K) true := by omega
    rw [vF_eq_getD K _ hlt, List.getD_reverse _ hlt,
      List.getD_append _ _ _ ((z + fl (2 * K) true).toNat) (by omega)]
    congr 1; omega

/-! ### The primitive `SF` and its reading on `W_K` -/

def SF : ℤ → ℝ := primZ (fun n => psF (omegaF n))

lemma SF_succ (n : ℤ) : SF (n + 1) = SF n + psiL lamF (omegaF n) := primZ_succ _ n

def Spre (V : List Bool) (i : ℕ) : ℝ := wsum psF (V.take i)

lemma Spre_succ (V : List Bool) (i : ℕ) (hi : i < V.length) :
    Spre V (i + 1) = Spre V i + psF (V.getD i false) := by
  unfold Spre
  rw [List.take_succ, List.getElem?_eq_getElem hi, Option.toList_some, wsum_append,
    List.getD_eq_getElem _ _ hi]
  simp [wsum]

/-- Reading formula: `S(z) = -λ₂^{2K} ψ_b + Spre(W_K, z + |σ^{2K}(b)|)`. -/
lemma SF_read (K : ℕ) (z : ℤ) (hz1 : -(fl (2 * K) true : ℤ) ≤ z) (hz2 : z ≤ fl (2 * K) false) :
    SF z = -(lF ^ (2 * K) * psF true) + Spre (WKF K) (z + fl (2 * K) true).toNat := by
  set c := fl (2 * K) true
  set T : ℤ → ℝ := fun z => -(lF ^ (2 * K) * psF true) + Spre (WKF K) (z + c).toNat
  have hT0 : T 0 = 0 := by
    simp only [T, zero_add, Int.toNat_natCast, Spre]
    rw [WKF_eq, show c = (fsubN (2 * K) [true]).length from rfl,
      List.take_append_of_le_length le_rfl, List.take_length, wsum_fsubN]
    simp [wsum_cons]
  have hTstep : ∀ z : ℤ, -(c : ℤ) ≤ z → z < fl (2 * K) false → T (z + 1) = T z + psF (omegaF z) := by
    intro z h1 h2
    simp only [T]
    rw [show (z + 1 + c).toNat = (z + c).toNat + 1 by omega,
      Spre_succ _ _ (by rw [WKF_length]; omega), ← omegaF_eq_WK K z h1 h2]
    ring
  have hup : ∀ m : ℕ, (m : ℤ) ≤ fl (2 * K) false → SF m = T m := by
    intro m hm
    induction m with
    | zero => simp [SF, primZ_zero, hT0]
    | succ m ih =>
      have := ih (by omega)
      rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring, SF_succ,
        hTstep m (by omega) (by omega), this]; rfl
  have hdown : ∀ m : ℕ, m ≤ c → SF (-(m : ℤ)) = T (-(m : ℤ)) := by
    intro m hm
    induction m with
    | zero => simp [SF, primZ_zero, hT0]
    | succ m ih =>
      have h1 := ih (by omega)
      have e1 := SF_succ (-((m + 1 : ℕ) : ℤ))
      have e2 := hTstep (-((m + 1 : ℕ) : ℤ)) (by push_cast; omega) (by push_cast; omega)
      rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring] at e1 e2
      have : psiL lamF (omegaF (-((m + 1 : ℕ) : ℤ))) = psF (omegaF (-((m + 1 : ℕ) : ℤ))) := rfl
      rw [this] at e1
      linarith
  rcases le_or_gt 0 z with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = m := ⟨z.toNat, by omega⟩
    exact hup m hz2
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, z = -(m : ℤ) := ⟨(-z).toNat, by omega⟩
    rw [hm]; exact hdown m (by omega)

/-- Prefix sums of `σ^m(b) σ^m(a)`. -/
lemma Spre_pair_bound (m k : ℕ) (hk : k ≤ (fsubN m [true, false]).length) :
    |Spre (fsubN m [true, false]) k| ≤ PF + BpreF := by
  unfold Spre
  rw [fsubN_cons] at hk ⊢
  rw [List.length_append] at hk
  rcases le_or_gt k (fsubN m [true]).length with h | h
  · rw [List.take_append_of_le_length h]
    linarith [prefix_bound m true k h, PF_nonneg]
  · rw [List.take_append, List.take_of_length_le h.le, wsum_append, wsum_fsubN]
    have h1 := prefix_bound m false (k - (fsubN m [true]).length) (by omega)
    have h2 : |lF ^ m * wsum psF [true]| ≤ PF := by
      simp only [wsum_cons, wsum_nil, add_zero]
      rw [abs_mul, abs_pow, abs_lF]
      have : rF ^ m ≤ 1 := pow_le_one₀ rF_pos.le rF_bounds.2.le
      nlinarith [abs_psF_le true, abs_nonneg (psF true), rF_pos]
    exact le_trans (abs_add_le _ _) (by linarith)

/-- **(B)** -/
theorem SF_bounded (z : ℤ) : |SF z| ≤ 2 * PF + BpreF := by
  set K := z.natAbs + 1
  have h1 := fl_true_ge (2 * K); have h2 := fl_false_ge (2 * K)
  rw [SF_read K z (by omega) (by omega)]
  have hk : (z + fl (2 * K) true).toNat ≤ (fsubN (2 * K) [true, false]).length := by
    have := WKF_length K; unfold WKF at this; omega
  have hb := Spre_pair_bound (2 * K) _ hk
  have hc : |lF ^ (2 * K) * psF true| ≤ PF := by
    rw [abs_mul, abs_pow, abs_lF]
    have : rF ^ (2 * K) ≤ 1 := pow_le_one₀ rF_pos.le rF_bounds.2.le
    nlinarith [abs_psF_le true, abs_nonneg (psF true), rF_pos]
  unfold WKF at *
  calc _ ≤ |-(lF ^ (2 * K) * psF true)| + |Spre (fsubN (2 * K) [true, false]) (z + ↑(fl (2 * K) true)).toNat| :=
        abs_add_le _ _
    _ ≤ _ := by rw [abs_neg]; linarith

/-! ### Supertile windows -/

section Window

variable (Sbar ej Cc : ℝ) (j : ℕ)

lemma Spre_append_left (A B : List Bool) (i : ℕ) (hi : i ≤ A.length) : Spre (A ++ B) i = Spre A i := by
  unfold Spre; rw [List.take_append_of_le_length hi]

lemma Spre_append_right (A B : List Bool) (i : ℕ) :
    Spre (A ++ B) (A.length + i) = wsum psF A + Spre B i := by
  unfold Spre; rw [List.take_append, List.take_of_length_le (by omega),
    show A.length + i - A.length = i by omega, wsum_append]

lemma tile_sum (x : Bool) (c : ℝ) :
    ∑ i ∈ range (fl j x), (c + Spre (fsubN j [x]) i - Sbar) = fl j x * (c + qF j x - Sbar) := by
  rw [sum_sub_distrib, sum_add_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul]
  have : ∑ i ∈ range (fl j x), Spre (fsubN j [x]) i = QF j x := rfl
  rw [this]; unfold qF
  have := fl_cast_pos j x
  field_simp

lemma partial_term (x : Bool) (c : ℝ) (hc : |c| ≤ Cc) (i : ℕ) (hi : i ≤ fl j x) :
    |c + Spre (fsubN j [x]) i - Sbar| ≤ Cc + BpreF + |Sbar| := by
  have := prefix_bound j x i hi
  have := abs_sub (c + Spre (fsubN j [x]) i) Sbar
  have := abs_add_le c (Spre (fsubN j [x]) i)
  unfold Spre at *
  linarith

/-- Windows starting at a tile boundary. -/
lemma tiles_window_aligned (he : ∀ x, |qF j x - Sbar| ≤ ej) (hej : 0 ≤ ej) :
    ∀ (Y : List Bool) (c : ℝ), (∀ k ≤ Y.length, |c + lF ^ j * wsum psF (Y.take k)| ≤ Cc) →
    ∀ ℓ, ℓ ≤ (fsubN j Y).length →
    |∑ i ∈ range ℓ, (c + Spre (fsubN j Y) i - Sbar)| ≤
      ℓ * (Cc + ej) + fl j false * (Cc + BpreF + |Sbar|) := by
  intro Y
  induction Y with
  | nil =>
    intro c hY ℓ hℓ
    rw [fsubN_nil] at hℓ; simp at hℓ; subst hℓ
    have hCc : 0 ≤ Cc := le_trans (abs_nonneg _) (hY 0 le_rfl)
    simp; have := BpreF_nonneg; positivity
  | cons y Y ih =>
    intro c hY ℓ hℓ
    have hCc : 0 ≤ Cc := le_trans (abs_nonneg _) (hY 0 (Nat.zero_le _))
    have hc : |c| ≤ Cc := by have := hY 0 (Nat.zero_le _); simpa [wsum] using this
    have hcons : fsubN j (y :: Y) = fsubN j [y] ++ fsubN j Y := fsubN_cons j y Y
    have hTl : (fsubN j [y]).length = fl j y := rfl
    have hΛ : (fl j y : ℝ) ≤ fl j false := by exact_mod_cast fl_le_false j y
    have hR0 : 0 ≤ Cc + BpreF + |Sbar| := by have := BpreF_nonneg; positivity
    rcases le_or_gt (fl j y) ℓ with h | h
    · -- full first tile, then recurse
      obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = fl j y + ℓ' := ⟨ℓ - fl j y, by omega⟩
      rw [sum_range_add]
      have e1 : ∑ i ∈ range (fl j y), (c + Spre (fsubN j (y :: Y)) i - Sbar) =
          fl j y * (c + qF j y - Sbar) := by
        rw [← tile_sum Sbar j y c]; apply sum_congr rfl; intro i hi
        rw [hcons, Spre_append_left _ _ _ (by rw [mem_range] at hi; omega)]
      have e2 : ∑ i ∈ range ℓ', (c + Spre (fsubN j (y :: Y)) (fl j y + i) - Sbar) =
          ∑ i ∈ range ℓ', ((c + lF ^ j * psF y) + Spre (fsubN j Y) i - Sbar) := by
        apply sum_congr rfl; intro i _
        rw [hcons, ← hTl, Spre_append_right, wsum_fsubN]; simp [wsum_cons]; ring
      rw [e1, e2]
      have hY' : ∀ k ≤ Y.length, |(c + lF ^ j * psF y) + lF ^ j * wsum psF (Y.take k)| ≤ Cc := by
        intro k hk
        have := hY (k + 1) (by simp; omega)
        rw [List.take_succ_cons, wsum_cons] at this
        convert this using 2; ring
      have hℓ' : ℓ' ≤ (fsubN j Y).length := by rw [hcons, List.length_append, hTl] at hℓ; omega
      have i1 := ih (c + lF ^ j * psF y) hY' ℓ' hℓ'
      have i2 : |(fl j y : ℝ) * (c + qF j y - Sbar)| ≤ fl j y * (Cc + ej) := by
        rw [abs_mul, Nat.abs_cast]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have := he y
        calc _ = |c + (qF j y - Sbar)| := by ring_nf
          _ ≤ |c| + |qF j y - Sbar| := abs_add_le _ _
          _ ≤ _ := by linarith
      push_cast
      calc _ ≤ |(fl j y : ℝ) * (c + qF j y - Sbar)| +
            |∑ i ∈ range ℓ', ((c + lF ^ j * psF y) + Spre (fsubN j Y) i - Sbar)| := abs_add_le _ _
        _ ≤ _ := by linarith
    · -- partial first tile
      have hb : ∀ i ∈ range ℓ, |c + Spre (fsubN j (y :: Y)) i - Sbar| ≤ Cc + BpreF + |Sbar| := by
        intro i hi; rw [mem_range] at hi
        rw [hcons, Spre_append_left _ _ _ (by omega)]
        exact partial_term Sbar Cc j y c hc i (by omega)
      have := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hb)
      rw [sum_const, card_range, nsmul_eq_mul] at this
      have hl : (ℓ : ℝ) ≤ fl j false := by
        have : (ℓ : ℝ) ≤ fl j y := by exact_mod_cast h.le
        linarith
      have : (0 : ℝ) ≤ ℓ * (Cc + ej) := by positivity
      nlinarith

/-- **General supertile window bound.** -/
lemma tiles_window (he : ∀ x, |qF j x - Sbar| ≤ ej) (hej : 0 ≤ ej) :
    ∀ (Y : List Bool) (c : ℝ), (∀ k ≤ Y.length, |c + lF ^ j * wsum psF (Y.take k)| ≤ Cc) →
    ∀ p ℓ, p + ℓ ≤ (fsubN j Y).length →
    |∑ i ∈ range ℓ, (c + Spre (fsubN j Y) (p + i) - Sbar)| ≤
      ℓ * (Cc + ej) + 2 * (fl j false * (Cc + BpreF + |Sbar|)) := by
  intro Y
  induction Y with
  | nil =>
    intro c hY p ℓ hℓ
    rw [fsubN_nil] at hℓ; simp at hℓ
    have hCc : 0 ≤ Cc := le_trans (abs_nonneg _) (hY 0 le_rfl)
    rw [hℓ.2]; simp; have := BpreF_nonneg; positivity
  | cons y Y ih =>
    intro c hY p ℓ hℓ
    have hCc : 0 ≤ Cc := le_trans (abs_nonneg _) (hY 0 (Nat.zero_le _))
    have hc : |c| ≤ Cc := by have := hY 0 (Nat.zero_le _); simpa [wsum] using this
    have hcons : fsubN j (y :: Y) = fsubN j [y] ++ fsubN j Y := fsubN_cons j y Y
    have hTl : (fsubN j [y]).length = fl j y := rfl
    have hΛ : (fl j y : ℝ) ≤ fl j false := by exact_mod_cast fl_le_false j y
    have hR0 : 0 ≤ Cc + BpreF + |Sbar| := by have := BpreF_nonneg; positivity
    have hY' : ∀ k ≤ Y.length, |(c + lF ^ j * psF y) + lF ^ j * wsum psF (Y.take k)| ≤ Cc := by
      intro k hk
      have := hY (k + 1) (by simp; omega)
      rw [List.take_succ_cons, wsum_cons] at this
      convert this using 2; ring
    have hshift : ∀ q, Spre (fsubN j (y :: Y)) (fl j y + q) = lF ^ j * psF y + Spre (fsubN j Y) q := by
      intro q; rw [hcons, ← hTl, Spre_append_right, wsum_fsubN]; simp [wsum_cons]
    rcases le_or_gt (fl j y) p with h | h
    · -- skip the first tile
      obtain ⟨p', rfl⟩ : ∃ p', p = fl j y + p' := ⟨p - fl j y, by omega⟩
      have e : ∑ i ∈ range ℓ, (c + Spre (fsubN j (y :: Y)) (fl j y + p' + i) - Sbar) =
          ∑ i ∈ range ℓ, ((c + lF ^ j * psF y) + Spre (fsubN j Y) (p' + i) - Sbar) := by
        apply sum_congr rfl; intro i _; rw [add_assoc, hshift]; ring
      rw [e]
      exact ih _ hY' p' ℓ (by rw [hcons, List.length_append, hTl] at hℓ; omega)
    · -- left partial piece of length `m`, then an aligned window
      set m := min ℓ (fl j y - p)
      obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', ℓ = m + ℓ' := ⟨ℓ - m, by omega⟩
      rw [hℓ', sum_range_add]
      have hpart : |∑ i ∈ range m, (c + Spre (fsubN j (y :: Y)) (p + i) - Sbar)| ≤
          fl j false * (Cc + BpreF + |Sbar|) := by
        have hb : ∀ i ∈ range m, |c + Spre (fsubN j (y :: Y)) (p + i) - Sbar| ≤ Cc + BpreF + |Sbar| := by
          intro i hi; rw [mem_range] at hi
          rw [hcons, Spre_append_left _ _ _ (by omega)]
          exact partial_term Sbar Cc j y c hc (p + i) (by omega)
        have := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hb)
        rw [sum_const, card_range, nsmul_eq_mul] at this
        have : (m : ℝ) ≤ fl j false := by
          have : (m : ℝ) ≤ fl j y := by exact_mod_cast (show m ≤ fl j y by omega)
          linarith
        nlinarith
      rcases Nat.eq_zero_or_pos ℓ' with h0 | hpos
      · subst h0
        simp only [range_zero, sum_empty, add_zero]
        have := mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (show (0 : ℝ) ≤ Cc + ej by linarith)
        have := mul_nonneg (Nat.cast_nonneg (fl j false) : (0 : ℝ) ≤ (fl j false : ℝ)) hR0
        push_cast
        linarith
      · -- here `p + m = fl j y`
        have hpm : p + m = fl j y := by omega
        have e : ∑ i ∈ range ℓ', (c + Spre (fsubN j (y :: Y)) (p + (m + i)) - Sbar) =
            ∑ i ∈ range ℓ', ((c + lF ^ j * psF y) + Spre (fsubN j Y) i - Sbar) := by
          apply sum_congr rfl; intro i _
          rw [← add_assoc, hpm, hshift]; ring
        rw [e]
        have hal := tiles_window_aligned Sbar ej Cc j he hej Y _ hY' ℓ'
          (by rw [hcons, List.length_append, hTl] at hℓ; omega)
        have : (m : ℝ) * (Cc + ej) ≥ 0 := by have := hej; positivity
        push_cast at hℓ' ⊢
        rw [hℓ'] at *
        calc _ ≤ |∑ i ∈ range m, (c + Spre (fsubN j (y :: Y)) (p + i) - Sbar)| +
              |∑ i ∈ range ℓ', ((c + lF ^ j * psF y) + Spre (fsubN j Y) i - Sbar)| := abs_add_le _ _
          _ ≤ _ := by push_cast; nlinarith

end Window

/-! ### (U) and the main theorem -/

/-- **(U)** -/
theorem SF_uniform : ∃ Sbar : ℝ, ∀ ε > 0, ∃ ℓ0 : ℕ, ∀ (n0 : ℤ) (ℓ : ℕ), ℓ0 ≤ ℓ →
    |∑ i ∈ range ℓ, (SF (n0 + i) - Sbar)| ≤ ε * ℓ := by
  obtain ⟨Sbar, hlim⟩ := qF_limit
  refine ⟨Sbar, fun ε hε => ?_⟩
  have hr := rF_bounds
  set C1 := KdF / (1 - rF) + KdF
  have hC1 : 0 ≤ C1 := by
    have : 0 ≤ KdF / (1 - rF) := div_nonneg KdF_nonneg (by linarith)
    simp only [C1]; linarith [KdF_nonneg]
  set D := C1 + 2 * PF + BpreF
  have hD : 0 ≤ D := by have := PF_nonneg; have := BpreF_nonneg; positivity
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * (D + 1)) by positivity) hr.2
  set Cc := rF ^ j * (2 * PF + BpreF)
  set ej := C1 * rF ^ j
  have hrj : 0 ≤ rF ^ j := pow_nonneg rF_pos.le j
  have hej : 0 ≤ ej := by positivity
  have hCc : 0 ≤ Cc := by have := PF_nonneg; have := BpreF_nonneg; positivity
  have hsmall : Cc + ej ≤ ε / 2 := by
    have : Cc + ej = rF ^ j * D := by simp only [Cc, ej, D]; ring
    rw [this]
    have h1 : rF ^ j * D ≤ ε / (2 * (D + 1)) * D := mul_le_mul_of_nonneg_right hj.le hD
    have h2 : ε / (2 * (D + 1)) * D ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  set Rt := 2 * (fl j false * (Cc + BpreF + |Sbar|))
  have hRt : 0 ≤ Rt := by have := BpreF_nonneg; positivity
  obtain ⟨ℓ0, hℓ0⟩ := exists_nat_gt (2 * Rt / ε)
  refine ⟨ℓ0, fun n0 ℓ hℓ => ?_⟩
  -- choose `K`
  set K := j + n0.natAbs + ℓ + 1
  have hK2 : j ≤ 2 * K := by omega
  have ht := fl_true_ge (2 * K); have hf := fl_false_ge (2 * K)
  set c := fl (2 * K) true
  have hread : ∀ i ∈ range ℓ, SF (n0 + i) - Sbar =
      -(lF ^ (2 * K) * psF true) + Spre (WKF K) ((n0 + c).toNat + i) - Sbar := by
    intro i hi; rw [mem_range] at hi
    rw [SF_read K _ (by omega) (by omega), show (n0 + ↑i + ↑c).toNat = (n0 + c).toNat + i by omega]
  rw [sum_congr rfl hread]
  have hW : WKF K = fsubN j (fsubN (2 * K - j) [true, false]) := by
    unfold WKF; rw [← fsubN_add]; congr 1; omega
  rw [hW]
  have hYc : ∀ k ≤ (fsubN (2 * K - j) [true, false]).length,
      |-(lF ^ (2 * K) * psF true) + lF ^ j * wsum psF ((fsubN (2 * K - j) [true, false]).take k)| ≤ Cc := by
    intro k hk
    have h1 := Spre_pair_bound (2 * K - j) k hk
    unfold Spre at h1
    have h2 : |lF ^ (2 * K) * psF true| ≤ rF ^ j * PF := by
      rw [abs_mul, abs_pow, abs_lF]
      have : rF ^ (2 * K) ≤ rF ^ j := pow_le_pow_of_le_one rF_pos.le hr.2.le hK2
      nlinarith [abs_psF_le true, abs_nonneg (psF true), pow_nonneg rF_pos.le (2 * K)]
    have h3 : |lF ^ j * wsum psF ((fsubN (2 * K - j) [true, false]).take k)| ≤ rF ^ j * (PF + BpreF) := by
      rw [abs_mul, abs_pow, abs_lF]; exact mul_le_mul_of_nonneg_left h1 hrj
    calc _ ≤ |-(lF ^ (2 * K) * psF true)| +
          |lF ^ j * wsum psF ((fsubN (2 * K - j) [true, false]).take k)| := abs_add_le _ _
      _ ≤ rF ^ j * PF + rF ^ j * (PF + BpreF) := by rw [abs_neg]; linarith
      _ = Cc := by simp only [Cc]; ring
  have hlen : (n0 + c).toNat + ℓ ≤ (fsubN j (fsubN (2 * K - j) [true, false])).length := by
    rw [← hW, WKF_length]; omega
  have hw := tiles_window Sbar ej Cc j (fun x => by have := hlim j x; simp only [ej, C1]; linarith)
    hej _ _ hYc _ ℓ hlen
  have hl : (ℓ0 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [div_lt_iff₀ hε] at hℓ0
  have : (ℓ : ℝ) * (Cc + ej) ≤ ℓ * (ε / 2) := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)
  nlinarith

/-- **The Fibonacci Σ7 laminate is hyperuniform.** -/
theorem fibonacci_hyperuniform : IsHyperuniformDeterministic (Sigma7Packing omegaF) := by
  obtain ⟨Sbar, hU⟩ := SF_uniform
  exact hyperuniform_of_bounded_uniform omegaF lamF lamF_nonneg SF SF_succ (2 * PF + BpreF)
    SF_bounded psF_ne Sbar hU

end

end TorquatoStillinger
