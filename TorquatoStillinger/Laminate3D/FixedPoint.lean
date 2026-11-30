module

public import TorquatoStillinger.Laminate3D.Kernel

@[expose] public section


/-!
# The fixed point `u = σ^∞(a)`, plane heights, and occurrences of `σ^K(σ²(a))`

* `uP n` is the `n`-th letter of the one-sided fixed point; `prefixU n` its prefix of length `n`;
* `TP n = |prefixU n|` are the plane heights (one plane per tile, at its start);
* `Y3 : ℤ → ℝ` mirrors them to a two-sided sequence (`Y3 (-n) = -TP n`);
* `occurrence`: for every `m`, the planes of `σ^{K+3}(u_m)` start at `λ₁^{K+3} TP m`, and the first
  `|σ^K(σ²(a))|` of them sit at `λ₁^{K+3} TP m + |(σ^K(σ²a)).take r|`.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

lemma subPN_false_prefix (k : ℕ) : subPN k [false] <+: subPN (k + 1) [false] := by
  rw [subPN_succ_single]
  simp only [sigP]
  rw [show [false, false, false, false, false, true] = [false] ++ [false, false, false, false, true] from rfl,
    subPN_append]
  exact List.prefix_append _ _

lemma subPN_false_prefix_le {k k' : ℕ} (h : k ≤ k') : subPN k [false] <+: subPN k' [false] := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (subPN_false_prefix _)

lemma subPN_length_pos (k : ℕ) (x : Bool) : 0 < (subPN k [x]).length := by
  induction k generalizing x with
  | zero => simp [subPN]
  | succ k ih =>
    rw [subPN_succ_single]
    cases x
    · simp only [sigP]
      rw [show [false, false, false, false, false, true] = [false] ++ [false, false, false, false, true] from rfl,
        subPN_append, List.length_append]
      have := ih false; omega
    · simp only [sigP]
      rw [show [false, true] = [false] ++ [true] from rfl, subPN_append, List.length_append]
      have := ih false; omega

lemma subPN_false_length_ge (k : ℕ) : k + 1 ≤ (subPN k [false]).length := by
  induction k with
  | zero => simp [subPN]
  | succ k ih =>
    rw [subPN_succ_single]
    simp only [sigP]
    rw [show [false, false, false, false, false, true] = [false] ++ [false, false, false, false, true] from rfl,
      subPN_append, List.length_append]
    have : 0 < (subPN k [false, false, false, false, true]).length := by
      rw [show [false, false, false, false, true] = [false] ++ [false, false, false, true] from rfl,
        subPN_append, List.length_append]
      have := subPN_length_pos k false; omega
    omega

/-- The fixed point. -/
def uP (n : ℕ) : Bool := (subPN (n + 1) [false]).getD n false

lemma uP_eq (k n : ℕ) (hn : n < (subPN k [false]).length) : uP n = (subPN k [false]).getD n false := by
  unfold uP
  rcases le_total (n + 1) k with h | h
  · obtain ⟨t, ht⟩ := subPN_false_prefix_le h
    rw [← ht, List.getD_append _ _ _ _ (by have := subPN_false_length_ge (n + 1); omega)]
  · obtain ⟨t, ht⟩ := subPN_false_prefix_le h
    rw [← ht, List.getD_append _ _ _ _ hn]

def prefixU (n : ℕ) : List Bool := (List.range n).map uP

lemma prefixU_eq (k n : ℕ) (hn : n ≤ (subPN k [false]).length) :
    prefixU n = (subPN k [false]).take n := by
  apply List.ext_getElem
  · simp [prefixU]; omega
  · intro i h1 h2
    simp only [prefixU, List.getElem_map, List.getElem_range, List.getElem_take]
    rw [uP_eq k i (by simp [prefixU] at h1; omega), List.getD_eq_getElem]

lemma prefixU_succ (n : ℕ) : prefixU (n + 1) = prefixU n ++ [uP n] := by
  simp [prefixU, List.range_succ]

/-- Plane heights. -/
def TP (n : ℕ) : ℝ := lenP (prefixU n)

lemma TP_succ (n : ℕ) : TP (n + 1) = TP n + ellP (uP n) := by
  unfold TP; rw [prefixU_succ, lenP_append]; simp [lenP]

lemma TP_zero : TP 0 = 0 := by simp [TP, prefixU, lenP]

lemma ellP_ge_one (x : Bool) : 1 ≤ ellP x := by
  cases x <;> simp [ellP] <;> linarith [s5_bounds.1]

lemma ellP_le (x : Bool) : ellP x ≤ laP := by
  cases x <;> simp [ellP, laP] <;> linarith [s5_bounds.1]

lemma TP_mono {m n : ℕ} (h : m ≤ n) : TP m ≤ TP n := by
  induction h with
  | refl => exact le_rfl
  | @step n' _ ih => rw [TP_succ]; linarith [ellP_ge_one (uP n')]

lemma TP_ge (n : ℕ) : (n : ℝ) ≤ TP n := by
  induction n with
  | zero => simp [TP_zero]
  | succ n ih => rw [TP_succ]; push_cast; linarith [ellP_ge_one (uP n)]

lemma TP_le (n : ℕ) : TP n ≤ n * laP := by
  induction n with
  | zero => simp [TP_zero]
  | succ n ih => rw [TP_succ]; push_cast; linarith [ellP_le (uP n)]

/-! ### Occurrences -/

/-- `σ^k` of a prefix of `u` is a prefix of `u`. -/
theorem occurrence (k m : ℕ) (r : ℕ) (hr : r ≤ (subPN k [uP m]).length) :
    TP ((subPN k (prefixU m)).length + r) = lamA ^ k * TP m + lenP ((subPN k [uP m]).take r) := by
  have hm1 : m + 1 ≤ (subPN m [false]).length := subPN_false_length_ge m
  -- `prefixU (m+1)` is a prefix of `σ^m(a)`
  have hp : prefixU (m + 1) <+: subPN m [false] := by
    rw [prefixU_eq m (m + 1) hm1]; exact List.take_prefix _ _
  obtain ⟨t, ht⟩ := hp
  have hbig : subPN (k + m) [false] = subPN k (prefixU m) ++ subPN k [uP m] ++ subPN k t := by
    rw [subPN_add, ← ht, prefixU_succ, subPN_append, subPN_append]
  have hlen : (subPN k (prefixU m)).length + r ≤ (subPN (k + m) [false]).length := by
    rw [hbig]; simp only [List.length_append]; omega
  unfold TP
  rw [prefixU_eq (k + m) _ hlen, hbig, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
    show (subPN k (prefixU m)).length + r - (subPN k (prefixU m)).length = r by omega,
    List.take_append_of_le_length hr, lenP_append, lenP_subPN]

/-- The block `σ^{K+3}(x)` starts with `σ^K(σ²(a))`. -/
lemma subPN_K3 (K : ℕ) (x : Bool) :
    ∃ t, subPN (K + 3) [x] = subPN K VP ++ t := by
  rw [show K + 3 = K + 2 + 1 by ring, subPN_succ_single]
  unfold VP
  rw [← subPN_add]
  cases x
  · simp only [sigP]
    rw [show [false, false, false, false, false, true] = [false] ++ [false, false, false, false, true] from rfl,
      subPN_append]
    exact ⟨_, rfl⟩
  · simp only [sigP]
    rw [show [false, true] = [false] ++ [true] from rfl, subPN_append]
    exact ⟨_, rfl⟩

lemma lenP_VP : lenP VP = 26 * laP + 6 := by
  unfold VP laP; simp [subPN, subP, sigP, lenP, ellP]; ring

/-- **Occurrence of the window word.** -/
theorem occurrence_window (K m r : ℕ) (hr : r ≤ (subPN K VP).length) :
    TP ((subPN (K + 3) (prefixU m)).length + r) =
      lamA ^ (K + 3) * TP m + lenP ((subPN K VP).take r) := by
  obtain ⟨t, ht⟩ := subPN_K3 K (uP m)
  have hr' : r ≤ (subPN (K + 3) [uP m]).length := by rw [ht, List.length_append]; omega
  rw [occurrence (K + 3) m r hr', ht, List.take_append_of_le_length hr]

/-! ### Two-sided heights -/

def Y3 (n : ℤ) : ℝ := if 0 ≤ n then TP n.toNat else -TP (-n).toNat

lemma Y3_nat (n : ℕ) : Y3 n = TP n := by simp [Y3]

lemma Y3_strictMono : StrictMono Y3 := by
  apply strictMono_int_of_lt_succ
  intro n
  rcases lt_trichotomy n (-1) with h | h | h
  · simp only [Y3, if_neg (show ¬ 0 ≤ n by omega), if_neg (show ¬ 0 ≤ n + 1 by omega)]
    rw [show (-n).toNat = (-(n + 1)).toNat + 1 by omega, TP_succ]
    linarith [ellP_ge_one (uP (-(n + 1)).toNat)]
  · subst h
    simp only [Y3]; norm_num
    rw [show (1 : ℕ) = 0 + 1 from rfl, TP_succ, TP_zero]; linarith [ellP_ge_one (uP 0)]
  · simp only [Y3, if_pos (show 0 ≤ n by omega), if_pos (show 0 ≤ n + 1 by omega)]
    rw [show (n + 1).toNat = n.toNat + 1 by omega, TP_succ]
    linarith [ellP_ge_one (uP n.toNat)]

lemma abs_Y3_ge (n : ℤ) : (|n| : ℝ) ≤ |Y3 n| := by
  unfold Y3
  split_ifs with h
  · rw [abs_of_nonneg (by exact_mod_cast h), abs_of_nonneg (le_trans (by positivity) (TP_ge _))]
    have := TP_ge n.toNat
    rwa [show ((n.toNat : ℕ) : ℝ) = (n : ℝ) by exact_mod_cast Int.toNat_of_nonneg h] at this
  · have h1 := TP_ge (-n).toNat
    rw [abs_of_neg (by exact_mod_cast (show n < 0 by omega)), abs_neg,
      abs_of_nonneg (le_trans (by positivity) h1)]
    have : (((-n).toNat : ℕ) : ℝ) = -(n : ℝ) := by
      have := Int.toNat_of_nonneg (show 0 ≤ -n by omega); exact_mod_cast this
    linarith

end

end TorquatoStillinger
