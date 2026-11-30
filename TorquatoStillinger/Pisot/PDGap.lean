module

public import TorquatoStillinger.Pisot.ProfileTools

@[expose] public section


/-!
# Period doubling: the exact paired-window identity

Fix an even `K ≥ 2` and `j ∈ ℤ`. The special block `n* = 2^K(4j+1) - 1` carries `A` and its partner
`n* + 2^K` carries `B`. Every other block within `h = 2^{K-1} - 1` of `n*` has the same letter as its
`2^K`-shift. With `D₀ = Y(n* + 2^K) - Y(n*)` and `Δ = h_B - h_A`:

* blocks below `n*` are translated by exactly `D₀`, blocks above by `D₀ + Δ`;
* hence the local chord sums satisfy the **exact identity**
  `Aloc(y) - Aloc'(y + D₀) = [rows of A at z*] - [rows of B at z*] + Σ_{upper} rowSum(H)`,
  with `H(t) = G(t) - G(t + Δ)` and `z* = Y(n*) - y`.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

/-- `Y_{s+k} = Y_s + Σ_{i<k} h(ω(s+i))` (local copy). -/
lemma bbY_add_sum (ω : ℤ → Bool) (s : ℤ) (k : ℕ) :
    blockBaseY ω (s + k) = blockBaseY ω s + ∑ i ∈ range k, blockHeight (ω (s + i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, show s + ((k + 1 : ℕ) : ℤ) = (s + k) + 1 by push_cast; ring,
      blockBaseY_succ, ih]; ring

section PD

variable (K : ℕ) (j : ℤ)

/-- Special block index. -/
def nsPD : ℤ := 2 ^ K * (4 * j + 1) - 1

/-- Half-range. -/
def hhPD : ℕ := 2 ^ (K - 1) - 1

lemma pd_local (hK : 1 ≤ K) (n : ℤ) (h1 : nsPD K j - hhPD K ≤ n) (h2 : n ≤ nsPD K j + hhPD K)
    (hne : n ≠ nsPD K j) : ωPD (n + 2 ^ K) = ωPD n := by
  unfold ωPD
  rw [show n + 2 ^ K + 1 = (n + 1) + 2 ^ K * 1 by ring]
  apply pdB_shift
  rintro ⟨c, hc⟩
  have hpow : (2 : ℤ) ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hh : (hhPD K : ℤ) = 2 ^ (K - 1) - 1 := by
    unfold hhPD; rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]; push_cast; ring
  unfold nsPD at h1 h2 hne
  rw [hh] at h1 h2
  have hP : (0 : ℤ) < 2 ^ (K - 1) := by positivity
  -- `n + 1 = 2^K c` and `|n + 1 - 2^K(4j+1)| < 2^K`, `≠ 0`
  have hd : n + 1 - 2 ^ K * (4 * j + 1) = 2 ^ K * (c - (4 * j + 1)) := by rw [hc]; ring
  rcases lt_trichotomy (c - (4 * j + 1)) 0 with h | h | h
  · have : 2 ^ K * (c - (4 * j + 1)) ≤ -2 ^ K := by nlinarith
    rw [hpow] at this hd; nlinarith
  · rw [h, mul_zero] at hd; exact hne (by linarith)
  · have : 2 ^ K ≤ 2 ^ K * (c - (4 * j + 1)) := by nlinarith
    rw [hpow] at this hd; nlinarith

lemma pd_special_letters (hKe : K % 2 = 0) :
    ωPD (nsPD K j) = false ∧ ωPD (nsPD K j + 2 ^ K) = true := by
  unfold ωPD nsPD
  rw [show 2 ^ K * (4 * j + 1) - 1 + 1 = 2 ^ K * (4 * j + 1) by ring,
    show 2 ^ K * (4 * j + 1) - 1 + 2 ^ K + 1 = 2 ^ K * (4 * j + 1) + 2 ^ K by ring,
    pdB_special_pair, pdB_pow_mul_odd K _ (by omega)]
  simp [hKe]

/-- `D₀`. -/
def D0PD : ℝ := blockBaseY ωPD (nsPD K j + 2 ^ K) - blockBaseY ωPD (nsPD K j)

lemma pd_lower_shift (hK : 1 ≤ K) (i : ℕ) (hi : i ≤ hhPD K) :
    blockBaseY ωPD (nsPD K j - i + 2 ^ K) = blockBaseY ωPD (nsPD K j - i) + D0PD K j := by
  unfold D0PD
  have e1 := bbY_add_sum ωPD (nsPD K j - i + 2 ^ K) i
  have e2 := bbY_add_sum ωPD (nsPD K j - i) i
  rw [show nsPD K j - i + 2 ^ K + i = nsPD K j + 2 ^ K by ring] at e1
  rw [show nsPD K j - i + i = nsPD K j by ring] at e2
  have hs : ∑ l ∈ range i, blockHeight (ωPD (nsPD K j - i + 2 ^ K + l)) =
      ∑ l ∈ range i, blockHeight (ωPD (nsPD K j - i + l)) := by
    apply sum_congr rfl; intro l hl; rw [mem_range] at hl
    rw [show nsPD K j - i + 2 ^ K + l = (nsPD K j - i + l) + 2 ^ K by ring,
      pd_local K j hK _ (by omega) (by omega) (by omega)]
  linarith

lemma pd_upper_shift (hK : 1 ≤ K) (hKe : K % 2 = 0) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ hhPD K + 1) :
    blockBaseY ωPD (nsPD K j + i + 2 ^ K) = blockBaseY ωPD (nsPD K j + i) + D0PD K j + (hB - hA) := by
  unfold D0PD
  obtain ⟨hA', hB'⟩ := pd_special_letters K j hKe
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have e1 := bbY_add_sum ωPD (nsPD K j + 2 ^ K) (i' + 1)
  have e2 := bbY_add_sum ωPD (nsPD K j) (i' + 1)
  rw [sum_range_succ'] at e1 e2
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one] at e1 e2
  rw [hA'] at e2; rw [hB'] at e1
  have hs : ∑ l ∈ range i', blockHeight (ωPD (nsPD K j + 2 ^ K + (l + 1))) =
      ∑ l ∈ range i', blockHeight (ωPD (nsPD K j + (l + 1))) := by
    apply sum_congr rfl; intro l hl; rw [mem_range] at hl
    rw [show nsPD K j + 2 ^ K + (l + 1) = (nsPD K j + (l + 1)) + 2 ^ K by ring,
      pd_local K j hK _ (by omega) (by omega) (by omega)]
  rw [show nsPD K j + ((i' + 1 : ℕ) : ℤ) + 2 ^ K = nsPD K j + 2 ^ K + ((i' : ℤ) + 1) by push_cast; ring,
    show nsPD K j + ((i' + 1 : ℕ) : ℤ) = nsPD K j + ((i' : ℤ) + 1) by push_cast; ring, e1, e2, hs]
  rw [show blockHeight true = hB from rfl, show blockHeight false = hA from rfl]
  ring

/-! ### Row sums under the shift -/

/-- Rows of a letter placed at relative height `z`. -/
def letterRows (Φ : ℝ → ℝ) (x : Bool) (z : ℝ) : ℝ :=
  ∑ k ∈ range (blockH x), (Φ (z + rowOff x false k) + Φ (z + rowOff x true k))

lemma rowSum_eq_letterRows (ω : ℤ → Bool) (Φ : ℝ → ℝ) (y : ℝ) (n : ℤ) :
    rowSum ω Φ y n = letterRows Φ (ω n) (blockBaseY ω n - y) := by
  unfold rowSum letterRows
  apply sum_congr rfl; intro k _
  rw [rowY_eq, rowY_eq]; ring_nf

lemma rowChord_lower (hK : 1 ≤ K) (R y : ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ hhPD K) :
    rowChord ωPD R (y + D0PD K j) (nsPD K j - i + 2 ^ K) = rowChord ωPD R y (nsPD K j - i) := by
  rw [← rowSum_chord, ← rowSum_chord, rowSum_eq_letterRows, rowSum_eq_letterRows,
    pd_local K j hK _ (by omega) (by omega) (by omega), pd_lower_shift K j hK i hi]
  congr 1; ring

lemma rowChord_upper (hK : 1 ≤ K) (hKe : K % 2 = 0) (R y : ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ hhPD K) :
    rowChord ωPD R (y + D0PD K j) (nsPD K j + i + 2 ^ K) =
      rowSum ωPD (fun t => chordLen R (t + (hB - hA))) y (nsPD K j + i) := by
  rw [← rowSum_chord, rowSum_eq_letterRows, rowSum_eq_letterRows,
    pd_local K j hK _ (by omega) (by omega) (by omega), pd_upper_shift K j hK hKe i hi1 (by omega)]
  unfold letterRows
  apply sum_congr rfl; intro k _; ring_nf

lemma rowChord_special (hKe : K % 2 = 0) (R y : ℝ) :
    rowChord ωPD R y (nsPD K j) = letterRows (chordLen R) false (blockBaseY ωPD (nsPD K j) - y) ∧
    rowChord ωPD R (y + D0PD K j) (nsPD K j + 2 ^ K) =
      letterRows (chordLen R) true (blockBaseY ωPD (nsPD K j) - y) := by
  obtain ⟨hA', hB'⟩ := pd_special_letters K j hKe
  constructor
  · rw [← rowSum_chord, rowSum_eq_letterRows, hA']
  · rw [← rowSum_chord, rowSum_eq_letterRows, hB']
    unfold D0PD; congr 1; ring

/-- Local chord sums. -/
def AlocPD (R y : ℝ) : ℝ := ∑ i ∈ range (2 * hhPD K + 1), rowChord ωPD R y (nsPD K j - hhPD K + i)
def AlocPD' (R y : ℝ) : ℝ := ∑ i ∈ range (2 * hhPD K + 1), rowChord ωPD R y (nsPD K j - hhPD K + i + 2 ^ K)

set_option maxHeartbeats 1000000 in
/-- **Exact paired-window identity.** -/
theorem pd_gap_identity (hK : 1 ≤ K) (hKe : K % 2 = 0) (R y : ℝ) :
    AlocPD K j R y - AlocPD' K j R (y + D0PD K j) =
      (letterRows (chordLen R) false (blockBaseY ωPD (nsPD K j) - y) -
        letterRows (chordLen R) true (blockBaseY ωPD (nsPD K j) - y)) +
      ∑ l ∈ range (hhPD K), rowSum ωPD (Hsh R (hB - hA)) y (nsPD K j + (l + 1 : ℕ)) := by
  set h := hhPD K
  unfold AlocPD AlocPD'
  rw [← sum_sub_distrib, show 2 * h + 1 = h + (1 + h) by ring, sum_range_add, sum_range_add]
  -- lower part cancels
  have hlow : ∑ i ∈ range h, (rowChord ωPD R y (nsPD K j - h + i) -
      rowChord ωPD R (y + D0PD K j) (nsPD K j - h + i + 2 ^ K)) = 0 := by
    apply sum_eq_zero; intro i hi; rw [mem_range] at hi
    have := rowChord_lower K j hK R y (h - i) (by omega) (by omega)
    rw [show nsPD K j - ((h - i : ℕ) : ℤ) = nsPD K j - h + i by push_cast [Nat.cast_sub hi.le]; ring] at this
    rw [this]; ring
  rw [hlow, zero_add, sum_range_one]
  simp only [add_zero, Nat.cast_add]
  obtain ⟨s1, s2⟩ := rowChord_special K j hKe R y
  rw [show nsPD K j - (h : ℤ) + (h : ℤ) = nsPD K j by ring, s1, s2]
  congr 1
  apply sum_congr rfl; intro l hl; rw [mem_range] at hl
  have hup := rowChord_upper K j hK hKe R y (l + 1) (by omega) (by omega)
  have e1 : nsPD K j - ((hhPD K : ℕ) : ℤ) + (((h : ℕ) : ℤ) + (((1 : ℕ) : ℤ) + (l : ℤ))) =
      nsPD K j + ((l + 1 : ℕ) : ℤ) := by simp only [h]; push_cast; ring
  rw [e1, hup, ← rowSum_chord]
  unfold rowSum Hsh
  rw [← sum_sub_distrib]
  push_cast
  apply sum_congr rfl; intro k _; ring

end PD

end

end TorquatoStillinger
