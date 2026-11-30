module

public import TorquatoStillinger.NonPisot.BlockReduce

@[expose] public section


/-!
# Supertile Abel summation on an occurrence of `σ^j(w)`

* `omegaSub`: the slab sequence (`uSeq` on `n ≥ 0`).
* Occurrences: if `w` occurs in `uSeq` at letter `t`, then `σ^j(w)` occurs at block
  `s = |σ^j(u[0,t))|`.
* `word_abel`: on such an occurrence,
  `|Σ_i ψ(ω(s+i)) F(Y_{s+i+1}) - λ₂^j · MTpos| ≤ Kseq j · Σ_i |ΔF|`.
* `MTpos_eq_scaled`: with `R = r λ₁^j`, `y = Y_s + λ₁^j (y₀ + δ)`, the main term is
  `λ₁^j · MTn` where `MTn` only involves PF lengths, `ε = (λ₂/λ₁)^j` and `δ`.
-/

namespace TorquatoStillinger

noncomputable section

/-- Left half: the reversed limit of `σ^{2k}(b)` (only used to define `ω` on `n < 0`). -/
def vSeq (n : ℕ) : Bool := ((substN (2 * (n + 1)) [true]).reverse).getD n false

/-- The substitution slab sequence `ω_sub : ℤ → Bool`. -/
def omegaSub (n : ℤ) : Bool := if 0 ≤ n then uSeq n.toNat else vSeq (-n - 1).toNat

lemma omegaSub_nat (n : ℕ) : omegaSub (n : ℤ) = uSeq n := by
  unfold omegaSub; simp

/-- `Y_{s+k} = Y_s + Σ_{i<k} h(ω(s+i))`. -/
lemma blockBaseY_add_sum (ω : ℤ → Bool) (s : ℤ) (k : ℕ) :
    blockBaseY ω (s + k) = blockBaseY ω s + ∑ i ∈ Finset.range k, blockHeight (ω (s + i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show s + ((k + 1 : ℕ) : ℤ) = (s + k) + 1 by push_cast; ring,
      blockBaseY_succ, ih]; ring

/-- `wsum f (l.take m) = Σ_{k<m} f (l.getD k false)`. -/
lemma wsum_take_eq_sum (f : Bool → ℝ) (l : List Bool) (m : ℕ) (hm : m ≤ l.length) :
    wsum f (l.take m) = ∑ k ∈ Finset.range m, f (l.getD k false) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    have hlt : m < l.length := by omega
    rw [List.take_succ, List.getElem?_eq_getElem hlt, Option.toList_some, wsum_append,
      List.getD_eq_getElem _ _ hlt]
    simp [wsum]

lemma wsum_eq_sum (f : Bool → ℝ) (l : List Bool) :
    wsum f l = ∑ k ∈ Finset.range l.length, f (l.getD k false) := by
  rw [← wsum_take_eq_sum f l l.length le_rfl, List.take_length]

/-- Occurrence transfer: `w` at letter `t` ⇒ `σ^j(w)` at block `|σ^j(u[0,t))|`. -/
lemma occurrence_substN (j t : ℕ) (w : List Bool)
    (hw : ∀ l < w.length, uSeq (t + l) = w.getD l false) (i : ℕ)
    (hi : i < (substN j w).length) :
    uSeq ((substN j (uPrefix t)).length + i) = (substN j w).getD i false := by
  have hpre : uPrefix (t + w.length) = uPrefix t ++ w := by
    rw [uPrefix_add]; congr 1
    apply List.ext_getElem (by simp)
    intro l h1 h2
    simp only [List.getElem_ofFn]
    rw [hw l (by simpa using h1), List.getD_eq_getElem _ _ (by simpa using h1)]
  have hlen : (substN j (uPrefix t)).length + i < (substN j (uPrefix (t + w.length))).length := by
    rw [hpre, substN_append, List.length_append]; omega
  rw [uSeq_substN_prefix j (t + w.length) _ hlen, hpre, substN_append,
    List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

/-- Block heights over a supertile occurrence sum to `ℓ_j(x)`. -/
lemma blockBaseY_supertile (ω : ℤ → Bool) (s : ℤ) (j : ℕ) (x : Bool)
    (hω : ∀ i < (substN j [x]).length, ω (s + i) = (substN j [x]).getD i false) :
    blockBaseY ω (s + (substN j [x]).length) = blockBaseY ω s + ellLen j x := by
  rw [blockBaseY_add_sum, ellLen, wsum_eq_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i hi
  rw [hω i (Finset.mem_range.mp hi)]

/-! ### Abel summation -/

lemma abel_single (ps G : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (Kb : ℝ)
    (hS : ∀ m, 1 ≤ m → m < n → |∑ k ∈ Finset.range m, ps k| ≤ Kb) :
    |∑ k ∈ Finset.range n, ps k * G k - (∑ k ∈ Finset.range n, ps k) * G (n - 1)| ≤
      Kb * ∑ k ∈ Finset.range (n - 1), |G (k + 1) - G k| := by
  -- Abel: Σ ps G - S_n G_{n-1} = - Σ_{k<n-1} S_{k+1} (G_{k+1} - G_k)
  have key : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), ps k * G k -
      (∑ k ∈ Finset.range (m + 1), ps k) * G m =
      -∑ k ∈ Finset.range m, (∑ i ∈ Finset.range (k + 1), ps i) * (G (k + 1) - G k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ (fun k => ps k * G k), Finset.sum_range_succ ps,
        Finset.sum_range_succ (fun k => (∑ i ∈ Finset.range (k + 1), ps i) * (G (k + 1) - G k))]
      linarith [ih]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, key m, abs_neg]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro k hk
  rw [Finset.mem_range] at hk
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hS (k + 1) (by omega) (by omega)) (abs_nonneg _)

/-- Main term with explicit positions: `Σ_l ψ(w_l) F(base + ℓ_j(w_0) + … + ℓ_j(w_l))`. -/
def MTpos (R y : ℝ) (j : ℕ) : List Bool → ℝ → ℝ
  | [], _ => 0
  | x :: w, base => psi x * chordLen R (base + ellLen j x - y) + MTpos R y j w (base + ellLen j x)

/-- **Word Abel lemma.** -/
theorem word_abel (ω : ℤ → Bool) (R y : ℝ) (j : ℕ) (w : List Bool) (s : ℤ)
    (hω : ∀ i < (substN j w).length, ω (s + i) = (substN j w).getD i false) :
    |∑ i ∈ Finset.range (substN j w).length,
        psi (ω (s + i)) * chordLen R (blockBaseY ω (s + i + 1) - y) -
      lam2 ^ j * MTpos R y j w (blockBaseY ω s)| ≤
      Kseq j * ∑ i ∈ Finset.range (substN j w).length,
        |chordLen R (blockBaseY ω (s + (i + 1) + 1) - y) - chordLen R (blockBaseY ω (s + i + 1) - y)| := by
  induction w generalizing s with
  | nil => simp [substN_nil, MTpos]
  | cons x w ih =>
    set nx := (substN j [x]).length
    have hlen : (substN j (x :: w)).length = nx + (substN j w).length := by
      rw [substN_cons, List.length_append]
    have hωx : ∀ i < nx, ω (s + i) = (substN j [x]).getD i false := by
      intro i hi
      have := hω i (by rw [hlen]; omega)
      rw [this, substN_cons, List.getD_append _ _ _ _ hi]
    have hωw : ∀ i < (substN j w).length, ω ((s + nx) + i) = (substN j w).getD i false := by
      intro i hi
      have := hω (nx + i) (by rw [hlen]; omega)
      rw [show s + ((nx + i : ℕ) : ℤ) = (s + nx) + i by push_cast; ring] at this
      rw [this, substN_cons, List.getD_append_right _ _ _ _ (by omega)]
      congr 1; omega
    have hnx : 1 ≤ nx := substN_length_pos j x
    set G : ℕ → ℝ := fun i => chordLen R (blockBaseY ω (s + i + 1) - y)
    -- split the range
    rw [hlen, Finset.sum_range_add, Finset.sum_range_add]
    have hshift : ∀ i : ℕ, s + ((nx + i : ℕ) : ℤ) = (s + nx) + i := by intro i; push_cast; ring
    have hshift2 : ∀ i : ℕ, s + ((nx + (i + 1) : ℕ) : ℤ) = (s + nx) + (i + 1 : ℕ) := by
      intro i; push_cast; ring
    simp_rw [hshift]
    -- first supertile
    have hS : ∀ m, 1 ≤ m → m < nx → |∑ k ∈ Finset.range m, psi (ω (s + k))| ≤ Kseq j := by
      intro m _ hm
      have : ∑ k ∈ Finset.range m, psi (ω (s + k)) = wsum psi ((substN j [x]).take m) := by
        rw [wsum_take_eq_sum _ _ _ (le_of_lt hm)]
        apply Finset.sum_congr rfl; intro k hk
        rw [hωx k (lt_trans (Finset.mem_range.mp hk) hm)]
      rw [this]; exact strict_prefix_bound j x m hm
    have h1 := abel_single (fun k => psi (ω (s + k))) G nx hnx (Kseq j) hS
    have hfull : ∑ k ∈ Finset.range nx, psi (ω (s + k)) = lam2 ^ j * psi x := by
      rw [← wsum_psi_substN, wsum_eq_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [hωx k (Finset.mem_range.mp hk)]
    rw [hfull] at h1
    have hend : G (nx - 1) = chordLen R (blockBaseY ω s + ellLen j x - y) := by
      simp only [G]
      rw [show s + ((nx - 1 : ℕ) : ℤ) + 1 = s + (nx : ℤ) by push_cast [Nat.cast_sub hnx]; ring,
        blockBaseY_supertile ω s j x hωx]
    rw [hend] at h1
    -- rest
    have h2 := ih (s + nx) hωw
    rw [blockBaseY_supertile ω s j x hωx] at h2
    have hMT : MTpos R y j (x :: w) (blockBaseY ω s) =
        psi x * chordLen R (blockBaseY ω s + ellLen j x - y) +
          MTpos R y j w (blockBaseY ω s + ellLen j x) := rfl
    rw [hMT]
    have hK0 : 0 ≤ Kseq j := le_trans (abs_nonneg _) (strict_prefix_bound j false 0 (substN_length_pos j false))
    have hvar1 : ∑ k ∈ Finset.range (nx - 1), |G (k + 1) - G k| ≤
        ∑ i ∈ Finset.range nx, |chordLen R (blockBaseY ω (s + (i + 1 : ℕ) + 1) - y) -
          chordLen R (blockBaseY ω (s + i + 1) - y)| := by
      have hsub : Finset.range (nx - 1) ⊆ Finset.range nx := Finset.range_mono (Nat.sub_le nx 1)
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
      apply Finset.sum_congr rfl; intro k _; simp only [G]
    set A1 := ∑ k ∈ Finset.range nx, psi (ω (s + k)) * chordLen R (blockBaseY ω (s + k + 1) - y)
    set A2 := ∑ k ∈ Finset.range (substN j w).length,
      psi (ω (s + nx + k)) * chordLen R (blockBaseY ω (s + nx + k + 1) - y)
    calc |A1 + A2 - lam2 ^ j * (psi x * chordLen R (blockBaseY ω s + ellLen j x - y) +
            MTpos R y j w (blockBaseY ω s + ellLen j x))|
        = |(A1 - lam2 ^ j * psi x * chordLen R (blockBaseY ω s + ellLen j x - y)) +
            (A2 - lam2 ^ j * MTpos R y j w (blockBaseY ω s + ellLen j x))| := by ring_nf
      _ ≤ |A1 - lam2 ^ j * psi x * chordLen R (blockBaseY ω s + ellLen j x - y)| +
            |A2 - lam2 ^ j * MTpos R y j w (blockBaseY ω s + ellLen j x)| := abs_add_le _ _
      _ ≤ Kseq j * ∑ i ∈ Finset.range nx, |chordLen R (blockBaseY ω (s + (i + 1 : ℕ) + 1) - y) -
              chordLen R (blockBaseY ω (s + i + 1) - y)| +
            Kseq j * ∑ i ∈ Finset.range (substN j w).length,
              |chordLen R (blockBaseY ω (s + nx + (i + 1 : ℕ) + 1) - y) -
                chordLen R (blockBaseY ω (s + nx + i + 1) - y)| := by
          apply add_le_add _ h2
          exact le_trans h1 (mul_le_mul_of_nonneg_left hvar1 hK0)
      _ = _ := by
          rw [mul_add]
          congr 2 <;> apply Finset.sum_congr rfl <;> intro i _ <;> push_cast [add_assoc] <;> rfl

/-! ### Scaling to the renormalised main term -/

lemma chordLen_scale (c r u : ℝ) (hc : 0 < c) : chordLen (c * r) (c * u) = c * chordLen r u := by
  unfold chordLen
  have : (c * r) ^ 2 - (c * u) ^ 2 = c ^ 2 * (r ^ 2 - u ^ 2) := by ring
  rw [this]
  rcases le_total 0 (r ^ 2 - u ^ 2) with h | h
  · rw [max_eq_left (mul_nonneg (sq_nonneg c) h), max_eq_left h, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq (le_of_lt hc)]; ring
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) h), max_eq_right h]; simp

/-- Renormalised main term: tiles with PF lengths `p`, corrections `ε q`, shifted by `y₀ + δ`. -/
def MTn (r y0 : ℝ) : List Bool → ℝ → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _, _ => 0
  | x :: w, P, Q, ε, δ =>
      psi x * chordLen r (P + pLen x + ε * (Q + qLen x) - y0 - δ) +
        MTn r y0 w (P + pLen x) (Q + qLen x) ε δ

lemma MTpos_eq_scaled (r y0 δ : ℝ) (j : ℕ) (w : List Bool) (Ys P Q : ℝ) :
    MTpos (r * lam1 ^ j) (Ys + lam1 ^ j * (y0 + δ)) j w (Ys + lam1 ^ j * P + lam2 ^ j * Q) =
      lam1 ^ j * MTn r y0 w P Q ((lam2 / lam1) ^ j) δ := by
  have hl : 0 < lam1 ^ j := pow_pos lam1_pos j
  induction w generalizing P Q with
  | nil => simp [MTpos, MTn]
  | cons x w ih =>
    simp only [MTpos, MTn]
    have harg : Ys + lam1 ^ j * P + lam2 ^ j * Q + ellLen j x - (Ys + lam1 ^ j * (y0 + δ)) =
        lam1 ^ j * (P + pLen x + (lam2 / lam1) ^ j * (Q + qLen x) - y0 - δ) := by
      rw [ellLen_eq, div_pow]; field_simp; ring
    have hbase : Ys + lam1 ^ j * P + lam2 ^ j * Q + ellLen j x =
        Ys + lam1 ^ j * (P + pLen x) + lam2 ^ j * (Q + qLen x) := by rw [ellLen_eq]; ring
    rw [harg, hbase, ih, mul_comm r, chordLen_scale _ _ _ hl]
    ring

end

end TorquatoStillinger
