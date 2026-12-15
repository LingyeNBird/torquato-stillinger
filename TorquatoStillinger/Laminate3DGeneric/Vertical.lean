module

public import TorquatoStillinger.Laminate3DGeneric.Window
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Generic 3D vertical slice kernel, fixed point, and Step B vertical lower bound

Proves Step B of Appendix B for arbitrary block data `D : BlockData`:
1. The slice-area kernel `Gz R z = (R² - z²)_+` integrates to `Hpw R lo hi t` (`integral_G_eq_Hpw`).
2. The bi-infinite block sequence `blkG : ℤ → Bool` (whose nonnegative half is the fixed point
   `uG = σ^∞(a)`) has strictly increasing block base elevations `YG D : ℤ → ℝ` with spacing
   `ellMin D ≤ YG D (n + 1) - YG D n ≤ ellMax D`.
3. Every level-`(K+3)` supertile `m ≥ 0` begins with an exact copy of `σ^K(σ²(a))`, yielding
   adjacent equal-length windows `I₁, I₂` whose `SvertG` integral difference is identically
   `DK_poly D (lam1 ^ K) (lam2 ^ K)` (`window_pair_generic`).
4. Cauchy–Schwarz over the disjoint level-`(K+3)` occurrences in `[0, M]` yields the uniform
   vertical lower bound (`vert_box_lower_generic`):
     `κ² * (DK_poly D X Y)² / (8 * PK D K * LaK D K) ≤ (1 / (2 * M)) * ∫ y in (-M)..M, (κ * SvertG - c)²`
   for every constant `c ∈ ℝ` and all `M ≥ 4 * PK D K`.
-/

namespace TorquatoStillinger.Generic3D

noncomputable section

open MeasureTheory intervalIntegral Set Finset

/-! ### 1. Slice kernel `Gz` and antiderivative identity `integral_G_eq_Hpw` -/

def Gz (R z : ℝ) : ℝ := max (R ^ 2 - z ^ 2) 0

def clampR (R z : ℝ) : ℝ := max (-R) (min z R)

lemma Gz_continuous (R : ℝ) : Continuous (Gz R) := by unfold Gz; fun_prop
lemma clampR_continuous (R : ℝ) : Continuous (clampR R) := by unfold clampR; fun_prop

lemma hasDerivWithinAt_Fz_clamp {R : ℝ} (hR : 0 < R) (z : ℝ) :
    HasDerivWithinAt (fun w => Fz R (clampR R w)) (Gz R z) (Ioi z) z := by
  have hFz : ∀ w, HasDerivAt (Fz R) (R ^ 2 - w ^ 2) w := by
    intro w
    have := ((hasDerivAt_id w).const_mul (R ^ 2)).sub ((hasDerivAt_pow 3 w).div_const 3)
    have e : (fun y => R ^ 2 * id y - y ^ 3 / 3) = Fz R := by funext y; simp [Fz]
    have e2 : R ^ 2 * 1 - ((3 : ℕ) : ℝ) * w ^ (3 - 1) / 3 = R ^ 2 - w ^ 2 := by norm_num
    rw [← e, ← e2]; exact this
  rcases lt_or_ge z (-R) with h1 | h1
  · have hG : Gz R z = 0 := by unfold Gz; rw [max_eq_right]; nlinarith
    rw [hG]
    apply (hasDerivWithinAt_const z _ (Fz R (-R))).congr_of_eventuallyEq
    · filter_upwards [Ioo_mem_nhdsGT h1] with w hw
      unfold clampR; rw [min_eq_left (by linarith [hw.2]), max_eq_left hw.2.le]
    · unfold clampR; rw [min_eq_left (by linarith), max_eq_left h1.le]
  rcases lt_or_ge z R with h2 | h2
  · have hG : Gz R z = R ^ 2 - z ^ 2 := by unfold Gz; rw [max_eq_left]; nlinarith
    rw [hG]
    apply (hFz z).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [Ioo_mem_nhdsGT h2] with w hw
      unfold clampR; rw [min_eq_left hw.2.le, max_eq_right (by linarith [hw.1])]
    · unfold clampR; rw [min_eq_left h2.le, max_eq_right h1]
  · have hG : Gz R z = 0 := by unfold Gz; rw [max_eq_right]; nlinarith
    rw [hG]
    apply (hasDerivWithinAt_const z _ (Fz R R)).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : z < w := hw
      unfold clampR; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · unfold clampR; rw [min_eq_right h2, max_eq_right (by linarith)]

theorem integral_Gz {R a b : ℝ} (hR : 0 < R) (hab : a ≤ b) :
    ∫ z in a..b, Gz R z = Fz R (clampR R b) - Fz R (clampR R a) := by
  apply integral_eq_sub_of_hasDeriv_right_of_le hab
  · exact (by unfold Fz; fun_prop : Continuous (fun w => Fz R w)).comp (clampR_continuous R)
      |>.continuousOn
  · intro z _; exact hasDerivWithinAt_Fz_clamp hR z
  · exact (Gz_continuous R).intervalIntegrable _ _

lemma Gz_symm (R z : ℝ) : Gz R (-z) = Gz R z := by unfold Gz; ring_nf

theorem integral_G_eq_Hpw {R lo hi : ℝ} (hR : 0 < R) (hlh : lo ≤ hi) (h2R : hi ≤ lo + 2 * R) (t : ℝ) :
    ∫ y in lo..hi, Gz R (t - y) = Hpw R lo hi t := by
  have e1 : ∫ y in lo..hi, Gz R (t - y) = ∫ y in lo..hi, Gz R (y - t) := by
    apply integral_congr; intro y _; simp only; rw [← Gz_symm]; ring_nf
  rw [e1, intervalIntegral.integral_comp_sub_right (fun z => Gz R z), integral_Gz hR (by linarith)]
  have hR0 := hR.le
  unfold clampR
  rcases le_total t (lo - R) with h | h
  · rw [Hpw_left hR0 hlh h2R h, min_eq_right (by linarith), min_eq_right (by linarith)]; ring
  rcases le_total t (hi - R) with h' | h'
  · rw [Hpw_P1 hR0 hlh h2R h h', min_eq_right (by linarith), min_eq_left (by linarith),
      max_eq_right (show -R ≤ R by linarith), max_eq_right (by linarith)]
  rcases le_total t (lo + R) with h'' | h''
  · rw [Hpw_P2 hR0 hlh h2R h' h'', min_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
  rcases le_total t (hi + R) with h3 | h3
  · rw [Hpw_P3 hR0 hlh h2R h'' h3, min_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith), max_eq_left (by linarith)]
  · rw [Hpw_right hR0 hlh h2R h3, min_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]; ring

/-! ### 2. Fixed point `uG = σ^∞(a)` and bi-infinite block elevations `YG D` -/

lemma subGN_false_prefix (k : ℕ) : subGN k [false] <+: subGN (k + 1) [false] := by
  rw [subGN_succ_single]; simp only [sigG]
  rw [show [false, false, false, false, false, true] = [false] ++ [false, false, false, false, true] from rfl,
    subGN_append]
  exact List.prefix_append _ _

lemma subGN_false_prefix_le {k k' : ℕ} (h : k ≤ k') : subGN k [false] <+: subGN k' [false] := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (subGN_false_prefix _)

lemma subGN_false_length_ge (k : ℕ) : k + 1 ≤ (subGN k [false]).length := by
  induction k with
  | zero => simp [subGN]
  | succ k ih =>
    rw [subGN_succ_single]; simp only [sigG]
    rw [show [false, false, false, false, false, true] = [false] ++ [false, false, false, false, true] from rfl,
      subGN_append, List.length_append]
    have : 0 < (subGN k [false, false, false, false, true]).length := by
      rw [show [false, false, false, false, true] = [false] ++ [false, false, false, true] from rfl,
        subGN_append, List.length_append]
      have := subGN_length_pos k false; omega
    omega

/-- One-sided fixed point `u = σ^∞(a)`. -/
def uG (n : ℕ) : Bool := (subGN (n + 1) [false])[n]'(by have := subGN_false_length_ge (n + 1); omega)

lemma uG_eq (k n : ℕ) (hn : n < (subGN k [false]).length) : uG n = (subGN k [false])[n]'hn := by
  unfold uG
  rcases le_total (n + 1) k with h | h
  · obtain ⟨t, ht⟩ := subGN_false_prefix_le h
    have h1 : n < (subGN (n + 1) [false]).length := by have := subGN_false_length_ge (n + 1); omega
    have hget : (subGN (n + 1) [false] ++ t)[n]'(by rw [ht]; exact hn) = (subGN (n + 1) [false])[n]'h1 :=
      List.getElem_append_left h1
    simpa [ht] using hget.symm
  · obtain ⟨t, ht⟩ := subGN_false_prefix_le h
    have hget : (subGN k [false] ++ t)[n]'(by rw [ht]; have := subGN_false_length_ge (n + 1); omega) =
        (subGN k [false])[n]'hn :=
      List.getElem_append_left hn
    simpa [ht] using hget

def prefixUG (n : ℕ) : List Bool := (List.range n).map uG

lemma prefixUG_length (n : ℕ) : (prefixUG n).length = n := by simp [prefixUG]

lemma prefixUG_eq (k n : ℕ) (hn : n ≤ (subGN k [false]).length) :
    prefixUG n = (subGN k [false]).take n := by
  apply List.ext_getElem
  · simp [prefixUG]; omega
  · intro i h1 _
    simp only [prefixUG, List.getElem_map, List.getElem_range, List.getElem_take]
    exact uG_eq k i (by simp [prefixUG] at h1; omega)

lemma prefixUG_succ (n : ℕ) : prefixUG (n + 1) = prefixUG n ++ [uG n] := by
  simp [prefixUG, List.range_succ]

/-- Two-sided block sequence `blkG : ℤ → Bool` (fixed point on `n ≥ 0`, reflected on `n < 0`). -/
def blkG (n : ℤ) : Bool := if 0 ≤ n then uG n.toNat else uG (-n - 1).toNat

lemma blkG_nat (n : ℕ) : blkG (n : ℤ) = uG n := by simp [blkG]

/-- Two-sided block base elevations `YG D : ℤ → ℝ` (`YG D 0 = 0`, `YG D (n+1) = YG D n + ellG D (blkG n)`). -/
def YG (D : BlockData) (n : ℤ) : ℝ :=
  if 0 ≤ n then lenG D (prefixUG n.toNat) else -(lenG D (prefixUG (-n).toNat))

lemma YG_zero (D : BlockData) : YG D 0 = 0 := by simp [YG, prefixUG, lenG]

lemma YG_nat (D : BlockData) (n : ℕ) : YG D (n : ℤ) = lenG D (prefixUG n) := by simp [YG]

lemma YG_succ (D : BlockData) (n : ℤ) : YG D (n + 1) = YG D n + ellG D (blkG n) := by
  rcases lt_trichotomy n (-1) with h | h | h
  · have hn0 : ¬ (0 : ℤ) ≤ n := by omega
    have hn1 : ¬ (0 : ℤ) ≤ n + 1 := by omega
    simp only [YG, blkG, hn0, hn1, ↓reduceIte]
    have hnat : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
    have hidx : (-(n + 1)).toNat = (-n - 1).toNat := by omega
    rw [hnat, prefixUG_succ, lenG_append, lenG_singleton, hidx]; ring
  · subst h
    simp only [YG, blkG]
    norm_num
    rw [show (1 : ℕ) = 0 + 1 from rfl, prefixUG_succ, lenG_append, lenG_singleton]
    simp [prefixUG, lenG]
  · have hn0 : (0 : ℤ) ≤ n := by omega
    have hn1 : (0 : ℤ) ≤ n + 1 := by omega
    simp only [YG, blkG, hn0, hn1, ↓reduceIte]
    have hnat : (n + 1).toNat = n.toNat + 1 := by omega
    rw [hnat, prefixUG_succ, lenG_append, lenG_singleton]

def ellMin (D : BlockData) : ℝ := min D.la D.lb
def ellMax (D : BlockData) : ℝ := max D.la D.lb

lemma ellMin_pos (D : BlockData) : 0 < ellMin D := lt_min D.hla D.hlb
lemma ellMax_pos (D : BlockData) : 0 < ellMax D := lt_max_of_lt_left D.hla
lemma ellMin_le_ellG (D : BlockData) (x : Bool) : ellMin D ≤ ellG D x := by
  cases x <;> simp [ellMin, ellG]
lemma ellG_le_ellMax (D : BlockData) (x : Bool) : ellG D x ≤ ellMax D := by
  cases x <;> simp [ellMax, ellG]

lemma YG_succ_ge (D : BlockData) (n : ℤ) : YG D n + ellMin D ≤ YG D (n + 1) := by
  rw [YG_succ]; linarith [ellMin_le_ellG D (blkG n)]

lemma YG_strictMono (D : BlockData) : StrictMono (YG D) :=
  strictMono_int_of_lt_succ (fun n => by linarith [YG_succ_ge D n, ellMin_pos D])

lemma YG_sub_ge (D : BlockData) {a b : ℤ} (h : a ≤ b) :
    ((b - a : ℤ) : ℝ) * ellMin D ≤ YG D b - YG D a := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := YG_succ_ge D (a + k)
    have h2 := ih (by omega)
    rw [show a + ((k + 1 : ℕ) : ℤ) = (a + (k : ℤ)) + 1 by push_cast; ring]
    have hcast : (((a + (k : ℤ) + 1 - a : ℤ) : ℝ)) = ((a + (k : ℤ) - a : ℤ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]; nlinarith

lemma abs_YG_ge (D : BlockData) (n : ℤ) : (|n| : ℝ) * ellMin D ≤ |YG D n| := by
  rcases le_total 0 n with h | h
  · have h1 := YG_sub_ge D h
    rw [YG_zero, sub_zero, sub_zero] at h1
    have hnn : 0 ≤ YG D n := le_trans (mul_nonneg (by exact_mod_cast h) (ellMin_pos D).le) h1
    rw [abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ n), abs_of_nonneg hnn]
    exact h1
  · have h1 := YG_sub_ge D h
    rw [YG_zero, zero_sub, zero_sub] at h1
    have hnp : YG D n ≤ 0 := by
      have : 0 ≤ ((-n : ℤ) : ℝ) * ellMin D := mul_nonneg (by exact_mod_cast (show 0 ≤ -n by omega)) (ellMin_pos D).le
      linarith
    rw [abs_of_nonpos (by exact_mod_cast h : (n : ℝ) ≤ 0), abs_of_nonpos hnp]
    simpa using h1

lemma lenG_prefixUG_ge (D : BlockData) (n : ℕ) : (n : ℝ) * ellMin D ≤ lenG D (prefixUG n) := by
  have h := YG_sub_ge D (show (0 : ℤ) ≤ n by omega)
  rw [YG_zero, YG_nat, sub_zero, sub_zero] at h
  simpa using h

/-! ### 3. Supertile occurrences in the fixed point `uG` -/

/-- Every `σ^{K+3}(x)` starts with `σ^K(σ²(a))`. -/
lemma subGN_K3 (K : ℕ) (x : Bool) : ∃ t, subGN (K + 3) [x] = subGN K VG ++ t := by
  rw [show K + 3 = K + 2 + 1 by ring, subGN_succ_single]
  unfold VG
  rw [← subGN_add]
  cases x
  · simp only [sigG]
    rw [show [false, false, false, false, false, true] = [false] ++ [false, false, false, false, true] from rfl,
      subGN_append]
    exact ⟨_, rfl⟩
  · simp only [sigG]
    rw [show [false, true] = [false] ++ [true] from rfl, subGN_append]
    exact ⟨_, rfl⟩

/-- Exact word match on `blkG` at the `m`-th level-`(K+3)` supertile occurrence:
for every `r < (subGN K VG).length`, `blkG (N_m + r) = (subGN K VG)[r]` and
`YG D (N_m + r) = YG D N_m + lenG D ((subGN K VG).take r)`. -/
theorem occurrence_window_generic (D : BlockData) (K m : ℕ) :
    let N := (subGN (K + 3) (prefixUG m)).length
    let W := subGN K VG
    (∀ r (hr : r < W.length), blkG ((N + r : ℕ) : ℤ) = W[r]) ∧
    (∀ r ≤ W.length, YG D ((N + r : ℕ) : ℤ) = YG D (N : ℤ) + lenG D (W.take r)) := by
  dsimp only
  set N := (subGN (K + 3) (prefixUG m)).length
  set W := subGN K VG
  have hm1 : m + 1 ≤ (subGN m [false]).length := subGN_false_length_ge m
  have hp : prefixUG (m + 1) <+: subGN m [false] := by
    rw [prefixUG_eq m (m + 1) hm1]; exact List.take_prefix _ _
  obtain ⟨t1, ht1⟩ := hp
  obtain ⟨t2, ht2⟩ := subGN_K3 K (uG m)
  have hbig : subGN ((K + 3) + m) [false] =
      subGN (K + 3) (prefixUG m) ++ W ++ (t2 ++ subGN (K + 3) t1) := by
    rw [subGN_add, ← ht1, prefixUG_succ, subGN_append, subGN_append, ht2]
    simp only [W, List.append_assoc]
  have hN_len : N + W.length ≤ (subGN ((K + 3) + m) [false]).length := by
    rw [hbig]; simp only [List.length_append, N]; omega
  constructor
  · intro r hr
    rw [blkG_nat, uG_eq ((K + 3) + m) (N + r) (by omega)]
    have hidx : (subGN ((K + 3) + m) [false])[N + r]'(by omega) = W[r] := by
      simp only [hbig, List.append_assoc]
      rw [List.getElem_append_right (by omega : N ≤ N + r),
          List.getElem_append_left (by omega : N + r - N < W.length)]
      congr 1; omega
    exact hidx
  · intro r hr
    rw [YG_nat, YG_nat, prefixUG_eq ((K + 3) + m) (N + r) (by omega),
        prefixUG_eq ((K + 3) + m) N (by omega)]
    simp only [hbig, List.append_assoc]
    rw [List.take_append_of_le_length (show N ≤ (subGN (K + 3) (prefixUG m)).length from le_rfl),
        List.take_length,
        List.take_append, List.take_of_length_le (show (subGN (K + 3) (prefixUG m)).length ≤ N + r by omega),
        show N + r - (subGN (K + 3) (prefixUG m)).length = r by omega,
        List.take_append_of_le_length hr, lenG_append]

/-! ### 4. Vertical slice sum `SvertG` and exact window-pair difference -/

/-- Sum of slice kernel values over all internal planes of block `n`. -/
def blockGz (D : BlockData) (R y : ℝ) (n : ℤ) : ℝ :=
  ((D.offs (blkG n)).map (fun τ => Gz R (YG D n + τ - y))).sum

/-- Truncated vertical slice-area sum over blocks `n ∈ [-B, B]`. -/
def SvertG (D : BlockData) (R : ℝ) (B : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc (-(B : ℤ)) B, blockGz D R y n

lemma list_continuous_sum (l : List ℝ) (f : ℝ → ℝ → ℝ) (hf : ∀ τ ∈ l, Continuous (f τ)) :
    Continuous (fun y : ℝ => (l.map (fun τ => f τ y)).sum) := by
  induction l with
  | nil => simp; exact continuous_const
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a (List.mem_cons_self ..)).add (ih (fun τ hτ => hf τ (List.mem_cons_of_mem a hτ)))

lemma blockGz_continuous (D : BlockData) (R : ℝ) (n : ℤ) : Continuous (fun y => blockGz D R y n) := by
  unfold blockGz
  exact list_continuous_sum _ _ (fun τ _ => (Gz_continuous R).comp (continuous_const.sub continuous_id))

lemma SvertG_continuous (D : BlockData) (R : ℝ) (B : ℕ) : Continuous (SvertG D R B) := by
  unfold SvertG
  exact continuous_finsetSum _ (fun n _ => blockGz_continuous D R n)

lemma integral_list_map_Gz (l : List ℝ) (z0 R lo hi : ℝ) (hR : 0 < R) (hlh : lo ≤ hi) (h2R : hi ≤ lo + 2 * R) :
    ∫ y in lo..hi, (l.map (fun τ => Gz R (z0 + τ - y))).sum =
      (l.map (fun τ => Hpw R lo hi (z0 + τ))).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hc1 : Continuous (fun y => Gz R (z0 + a - y)) :=
      (Gz_continuous R).comp (continuous_const.sub continuous_id)
    have hc2 : Continuous (fun y => (t.map (fun τ => Gz R (z0 + τ - y))).sum) :=
      list_continuous_sum t (fun τ y => Gz R (z0 + τ - y))
        (fun τ _ => (Gz_continuous R).comp (continuous_const.sub continuous_id))
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        integral_G_eq_Hpw hR hlh h2R (z0 + a), ih]

lemma integral_SvertG (D : BlockData) {R lo hi : ℝ} (hR : 0 < R) (hlh : lo ≤ hi) (h2R : hi ≤ lo + 2 * R) (B : ℕ) :
    ∫ y in lo..hi, SvertG D R B y =
      ∑ n ∈ Finset.Icc (-(B : ℤ)) B, ((D.offs (blkG n)).map (fun τ => Hpw R lo hi (YG D n + τ))).sum := by
  unfold SvertG
  have hint : ∀ n ∈ Finset.Icc (-(B : ℤ)) B, IntervalIntegrable (fun y => blockGz D R y n) volume lo hi :=
    fun n _ => (blockGz_continuous D R n).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  exact integral_list_map_Gz (D.offs (blkG n)) (YG D n) R lo hi hR hlh h2R

/-- Evaluating a function `g` on all planes of a contiguous block segment matching a word `w`
equals summing `g (S + h)` over `planeOffs D w`. -/
lemma block_seg_sum_eq_planeOffs (D : BlockData) (g : ℝ → ℝ) (w : List Bool) :
    ∀ (N : ℕ) (S : ℝ),
      (∀ r (hr : r < w.length), blkG ((N + r : ℕ) : ℤ) = w[r]) →
      (∀ r ≤ w.length, YG D ((N + r : ℕ) : ℤ) = S + lenG D (w.take r)) →
      ∑ r ∈ Finset.range w.length, ((D.offs (blkG ((N + r : ℕ) : ℤ))).map (fun τ => g (YG D ((N + r : ℕ) : ℤ) + τ))).sum =
        ((planeOffs D w).map (fun h => g (S + h))).sum := by
  induction w with
  | nil => intro _ _ _ _; simp [planeOffs]
  | cons x t ih =>
    intro N S hblk hY
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [Nat.add_zero, planeOffs, List.map_append, List.sum_append, List.map_map]
    have h0_blk : blkG (N : ℤ) = x := hblk 0 (by simp)
    have h0_Y : YG D (N : ℤ) = S := by
      have := hY 0 (Nat.zero_le _); simpa [lenG] using this
    rw [h0_blk, h0_Y]
    have hih := ih (N + 1) (S + ellG D x)
      (fun r hr => by
        have := hblk (r + 1) (by simp; omega)
        rw [show N + 1 + r = N + (r + 1) by omega]
        simpa using this)
      (fun r hr => by
        have := hY (r + 1) (by simp; omega)
        rw [show N + 1 + r = N + (r + 1) by omega, this, List.take_succ_cons, lenG_cons]; ring)
    have hsum_eq :
        ∑ k ∈ Finset.range t.length,
          ((D.offs (blkG ((N + (k + 1) : ℕ) : ℤ))).map (fun τ => g (YG D ((N + (k + 1) : ℕ) : ℤ) + τ))).sum =
        ∑ k ∈ Finset.range t.length,
          ((D.offs (blkG (((N + 1) + k : ℕ) : ℤ))).map (fun τ => g (YG D (((N + 1) + k : ℕ) : ℤ) + τ))).sum := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [show N + (k + 1) = N + 1 + k by omega]
    rw [hsum_eq, hih, add_comm]
    congr 2
    apply List.map_congr_left
    intro h _; dsimp only [Function.comp_apply]; congr 1; ring

private lemma list_map_sub_sum (l : List ℝ) (f1 f2 : ℝ → ℝ) :
    (l.map f1).sum - (l.map f2).sum = (l.map (fun τ => f1 τ - f2 τ)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons]; linarith

private lemma list_map_zero_sum (l : List ℝ) (f : ℝ → ℝ) (hf : ∀ τ ∈ l, f τ = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, hf a (List.mem_cons_self ..),
      ih (fun τ hτ => hf τ (List.mem_cons_of_mem a hτ)), add_zero]

/-- **Exact window-pair difference** at occurrence `m` of `σ^{K+3}(u_m)`:
for `B` covering the occurrence, `∫_{I_2} SvertG - ∫_{I_1} SvertG = DK_poly D (lam1 ^ K) (lam2 ^ K)`. -/
theorem window_pair_generic (D : BlockData) (K m B : ℕ)
    (hB : (subGN (K + 3) (prefixUG m)).length + (subGN K VG).length ≤ B) :
    let N := (subGN (K + 3) (prefixUG m)).length
    let S := YG D (N : ℤ)
    (∫ y in (S + lo2K D K)..(S + lo2K D K + LaK D K), SvertG D (RK D K) B y) -
    (∫ y in (S + lo1K D K)..(S + lo1K D K + LaK D K), SvertG D (RK D K) B y) =
      DK_poly D (lam1 ^ K) (lam2 ^ K) := by
  dsimp only
  set N := (subGN (K + 3) (prefixUG m)).length
  set S := YG D (N : ℤ)
  set W := subGN K VG
  have hLa := LaK_pos D K
  have hLb := LbK_pos D K
  have hR := RK_pos D K
  have h2R : ∀ lo : ℝ, lo + LaK D K ≤ lo + 2 * RK D K := fun lo => by unfold RK; linarith
  rw [integral_SvertG D hR (by linarith) (h2R _) B,
      integral_SvertG D hR (by linarith) (h2R _) B,
      ← Finset.sum_sub_distrib]
  have hsub : ∀ n : ℤ,
      ((D.offs (blkG n)).map (fun τ => Hpw (RK D K) (S + lo2K D K) (S + lo2K D K + LaK D K) (YG D n + τ))).sum -
      ((D.offs (blkG n)).map (fun τ => Hpw (RK D K) (S + lo1K D K) (S + lo1K D K + LaK D K) (YG D n + τ))).sum =
      ((D.offs (blkG n)).map (fun τ => gDiffG D K S (YG D n + τ))).sum := fun n =>
    list_map_sub_sum _ _ _
  simp_rw [hsub]
  obtain ⟨hblk_occ, hY_occ⟩ := occurrence_window_generic D K m
  have hleft : ∀ t, t ≤ S → gDiffG D K S t = 0 := by
    intro t ht; unfold gDiffG
    rw [Hpw_left hR.le (by linarith) (h2R _) (by unfold lo2K; linarith),
        Hpw_left hR.le (by linarith) (h2R _) (by unfold lo1K; linarith)]; ring
  have hlenW : lenG D W = 26 * LaK D K + 6 * LbK D K := lenG_VG_subGN D K
  have hright : ∀ t, S + lenG D W ≤ t → gDiffG D K S t = 0 := by
    intro t ht; unfold gDiffG
    rw [hlenW] at ht
    rw [Hpw_right hR.le (by linarith) (h2R _) (by unfold lo2K RK; linarith),
        Hpw_right hR.le (by linarith) (h2R _) (by unfold lo1K RK; linarith)]; ring
  have himg : (Finset.range W.length).image (fun r => ((N + r : ℕ) : ℤ)) ⊆ Finset.Icc (-(B : ℤ)) B := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_range] at hn
    obtain ⟨r, hr, rfl⟩ := hn
    simp only [Finset.mem_Icc]; constructor <;> omega
  rw [← Finset.sum_subset himg (fun n _ hnot => ?_)]
  · rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
    rw [block_seg_sum_eq_planeOffs D (gDiffG D K S) W N S hblk_occ hY_occ]
    exact window_diff_generic D K S
  · simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hnot
    apply list_map_zero_sum; intro τ hτ
    have hτb := D.hoffs (blkG n) τ hτ
    rcases lt_or_ge n (N : ℤ) with h | h
    · apply hleft
      have hsucc_le : YG D (n + 1) ≤ YG D (N : ℤ) := (YG_strictMono D).monotone (by omega)
      rw [YG_succ] at hsucc_le
      have hτ_lt : τ < ellG D (blkG n) := by unfold ellG; exact hτb.2
      linarith
    · have hge : ((N + W.length : ℕ) : ℤ) ≤ n := by
        by_contra hc; push Not at hc
        exact hnot (n - N).toNat (by omega) (by omega)
      apply hright
      have hle := (YG_strictMono D).monotone hge
      have hW_end := hY_occ W.length le_rfl
      rw [List.take_length] at hW_end
      linarith [hτb.1]

/-! ### 5. Cauchy–Schwarz over disjoint occurrences (Step B lower bound) -/

lemma sq_integral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Continuous f) :
    (∫ y in a..b, f y) ^ 2 / (b - a) ≤ ∫ y in a..b, f y ^ 2 := by
  set m := (∫ y in a..b, f y) / (b - a)
  have hba : 0 < b - a := by linarith
  have h0 : 0 ≤ ∫ y in a..b, (f y - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun y _ => sq_nonneg _)
  have hi1 : IntervalIntegrable (fun y => f y ^ 2) volume a b := (hf.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y => 2 * m * f y) volume a b :=
    (continuous_const.mul hf).intervalIntegrable _ _
  have e : ∫ y in a..b, (f y - m) ^ 2 =
      (∫ y in a..b, f y ^ 2) - 2 * m * (∫ y in a..b, f y) + m ^ 2 * (b - a) := by
    have : ∀ y, (f y - m) ^ 2 = (f y ^ 2 - 2 * m * f y) + m ^ 2 := fun y => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [e] at h0
  have : (∫ y in a..b, f y) ^ 2 / (b - a) = 2 * m * (∫ y in a..b, f y) - m ^ 2 * (b - a) := by
    simp only [m]; field_simp; ring
  linarith

lemma pair_lower {f : ℝ → ℝ} (hf : Continuous f) (p q r w κ c : ℝ) (hq : q = p + w) (hr : r = q + w)
    (hw : 0 < w) :
    κ ^ 2 * ((∫ y in q..r, f y) - ∫ y in p..q, f y) ^ 2 / (2 * w) ≤
      ∫ y in p..r, (κ * f y - c) ^ 2 := by
  subst hq hr
  have hg : Continuous (fun y => κ * f y - c) := (continuous_const.mul hf).sub continuous_const
  have h1 := sq_integral_le (show p < p + w by linarith) hg
  have h2 := sq_integral_le (show p + w < p + w + w by linarith) hg
  have hsplit : ∫ y in p..(p + w + w), (κ * f y - c) ^ 2 =
      (∫ y in p..(p + w), (κ * f y - c) ^ 2) + ∫ y in (p + w)..(p + w + w), (κ * f y - c) ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals ((hg.pow 2).intervalIntegrable _ _)
      ((hg.pow 2).intervalIntegrable _ _)).symm
  have ei : ∀ a b : ℝ, ∫ y in a..b, (κ * f y - c) = κ * (∫ y in a..b, f y) - c * (b - a) := by
    intro a b
    have i1 : IntervalIntegrable (fun y => κ * f y) volume a b := (continuous_const.mul hf).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [ei] at h1 h2
  rw [hsplit]
  set A1 := ∫ y in p..(p + w), f y
  set A2 := ∫ y in (p + w)..(p + w + w), f y
  have e1 : p + w - p = w := by ring
  have e2 : p + w + w - (p + w) = w := by ring
  rw [e1] at h1; rw [e2] at h2
  have key : κ ^ 2 * (A2 - A1) ^ 2 / (2 * w) ≤ (κ * A1 - c * w) ^ 2 / w + (κ * A2 - c * w) ^ 2 / w := by
    rw [← add_div, div_le_div_iff₀ (by positivity) hw]
    nlinarith [sq_nonneg (κ * A1 - c * w + (κ * A2 - c * w))]
  linarith

lemma integral_ge_sum_sub {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y)
    (S a b : ℕ → ℝ) (hS : ∀ m, S m ≤ a m) (hab : ∀ m, a m ≤ b m) (hb : ∀ m, b m ≤ S (m + 1)) :
    ∀ n, ∑ m ∈ Finset.range n, ∫ y in (a m)..(b m), g y ≤ ∫ y in (S 0)..(S n), g y := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have split : ∫ y in (S 0)..(S (n + 1)), g y = (∫ y in (S 0)..(S n), g y) + ∫ y in (S n)..(S (n + 1)), g y :=
      (intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
    rw [Finset.sum_range_succ, split]
    have := intervalIntegral.integral_mono_interval (μ := volume) (hS n) (hab n) (hb n)
      (Filter.Eventually.of_forall (fun y => hg0 y)) (hg.intervalIntegrable (S n) (S (n + 1)))
    linarith

/-- Maximum spacing between consecutive level-`(K+3)` supertile occurrences. -/
def PK (D : BlockData) (K : ℕ) : ℝ := max (LaK D (K + 3)) (LbK D (K + 3))

lemma PK_pos (D : BlockData) (K : ℕ) : 0 < PK D K := lt_max_of_lt_left (LaK_pos D (K + 3))

lemma LaK_le_linear (D : BlockData) (K : ℕ) :
    LaK D K ≤ 2 * (D.la + D.lb) * lam1 ^ K ∧ LbK D K ≤ 2 * (D.la + D.lb) * lam1 ^ K := by
  have hcl := len_mom_closed D K
  unfold LaK LbK
  rw [hcl.1, hcl.2.1]
  unfold cfLa cfLb
  set X := lam1 ^ K
  set Y := lam2 ^ K
  have hX : 0 < X := pow_pos lam1_pos K
  have hY0 : 0 < Y := pow_pos lam2_pos K
  have hYX : Y ≤ X := pow_le_pow_left₀ lam2_pos.le (by linarith [lam2_lt_one, lam1_gt_five]) K
  have hs := s5_bounds
  have hla := D.hla; have hlb := D.hlb
  have ha1 : s5 * D.la * (X - Y) ≤ 3 * D.la * X := by
    have h1 : s5 * (X - Y) ≤ 3 * X := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 hla.le; linarith
  have hb1 : s5 * D.lb * (X - Y) ≤ 3 * D.lb * X := by
    have h1 : s5 * (X - Y) ≤ 3 * X := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 hlb.le; linarith
  have ha0 : 0 ≤ s5 * D.la * (X - Y) := by
    have : 0 ≤ s5 * (X - Y) := mul_nonneg s5_pos.le (sub_nonneg.mpr hYX)
    nlinarith
  have hb0 : 0 ≤ s5 * D.lb * (X - Y) := by
    have : 0 ≤ s5 * (X - Y) := mul_nonneg s5_pos.le (sub_nonneg.mpr hYX)
    nlinarith
  constructor <;> nlinarith

lemma LaK_ge_linear (D : BlockData) (K : ℕ) :
    (ellMin D / 2) * lam1 ^ K ≤ LaK D K := by
  have hcl := len_mom_closed D K
  unfold LaK
  rw [hcl.1]
  unfold cfLa
  set X := lam1 ^ K
  set Y := lam2 ^ K
  have hX : 0 < X := pow_pos lam1_pos K
  have hY0 : 0 < Y := pow_pos lam2_pos K
  have hYX : Y ≤ X := pow_le_pow_left₀ lam2_pos.le (by linarith [lam2_lt_one, lam1_gt_five]) K
  have hmin1 : ellMin D ≤ D.la := min_le_left _ _
  have hla := D.hla; have hlb := D.hlb
  have ha0 : 0 ≤ s5 * D.la * (X - Y) := by
    have : 0 ≤ s5 * (X - Y) := mul_nonneg s5_pos.le (sub_nonneg.mpr hYX)
    nlinarith
  have hb0 : 0 ≤ s5 * D.lb * (X - Y) := by
    have : 0 ≤ s5 * (X - Y) := mul_nonneg s5_pos.le (sub_nonneg.mpr hYX)
    nlinarith
  have h1 : ellMin D / 2 * X ≤ 1 / 2 * D.la * X := by nlinarith
  nlinarith

lemma PK_le_linear (D : BlockData) (K : ℕ) :
    PK D K ≤ 2 * (D.la + D.lb) * lam1 ^ 3 * lam1 ^ K := by
  unfold PK
  have h := LaK_le_linear D (K + 3)
  rw [pow_add] at h
  exact max_le (by linarith [h.1]) (by linarith [h.2])

/-- **Step B vertical mean-square lower bound (Equation (B.2) in Appendix B)**:
for every level `K`, every `κ, c ∈ ℝ`, every `M ≥ 4 * PK D K`, and every block cutoff `B`
satisfying `M + lenG D (subGN K VG) ≤ (B : ℝ) * ellMin D`:
  `κ² * (DK_poly D (lam1 ^ K) (lam2 ^ K))² / (8 * PK D K * LaK D K) ≤`
  `(1 / (2 * M)) * ∫ y in (-M)..M, (κ * SvertG D (RK D K) B y - c)²`. -/
theorem vert_box_lower_generic (D : BlockData) (K : ℕ) (κ c M : ℝ) (B : ℕ)
    (hM : 4 * PK D K ≤ M)
    (hB : M + lenG D (subGN K VG) ≤ (B : ℝ) * ellMin D) :
    κ ^ 2 * (DK_poly D (lam1 ^ K) (lam2 ^ K)) ^ 2 / (8 * PK D K * LaK D K) ≤
      1 / (2 * M) * ∫ y in (-M)..M, (κ * SvertG D (RK D K) B y - c) ^ 2 := by
  set w := LaK D K
  set P := PK D K
  set DK := DK_poly D (lam1 ^ K) (lam2 ^ K)
  have hw : 0 < w := LaK_pos D K
  have hP : 0 < P := PK_pos D K
  have hM0 : 0 < M := by linarith
  set g : ℝ → ℝ := fun y => (κ * SvertG D (RK D K) B y - c) ^ 2
  have hgc : Continuous g := ((continuous_const.mul (SvertG_continuous D _ B)).sub continuous_const).pow 2
  have hg0 : ∀ y, 0 ≤ g y := fun y => sq_nonneg _
  -- Number of level-(K+3) supertile occurrences inside `[0, M]`
  set n0 := ⌊M / P⌋₊ - 1 with hn0
  have hfl : M / P - 1 < (⌊M / P⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hfl2 : (⌊M / P⌋₊ : ℝ) ≤ M / P := Nat.floor_le (by positivity)
  have hge4 : (4 : ℝ) ≤ M / P := by rw [le_div_iff₀ hP]; linarith
  have hn0r : (n0 : ℝ) = (⌊M / P⌋₊ : ℝ) - 1 := by
    rw [hn0, Nat.cast_sub (by exact_mod_cast (show (1 : ℝ) ≤ ⌊M / P⌋₊ by linarith))]; simp
  -- Occurrence base elevations `S m = YG D (subGN (K + 3) (prefixUG m)).length`
  set N : ℕ → ℕ := fun m => (subGN (K + 3) (prefixUG m)).length
  set S : ℕ → ℝ := fun m => YG D (N m : ℤ)
  set a : ℕ → ℝ := fun m => S m + lo1K D K
  set b : ℕ → ℝ := fun m => a m + w + w
  have hS_step : ∀ m : ℕ, S (m + 1) = S m + lenG D (subGN (K + 3) [uG m]) := by
    intro m
    dsimp only [S, N]
    rw [YG_nat, YG_nat]
    have hm1 : m + 1 ≤ (subGN m [false]).length := subGN_false_length_ge m
    have hp : prefixUG (m + 1) <+: subGN m [false] := by
      rw [prefixUG_eq m (m + 1) hm1]; exact List.take_prefix _ _
    obtain ⟨t, ht⟩ := hp
    have hbig : subGN ((K + 3) + m) [false] =
        subGN (K + 3) (prefixUG (m + 1)) ++ subGN (K + 3) t := by
      rw [subGN_add, ← ht, subGN_append]
    have hsplit : subGN (K + 3) (prefixUG (m + 1)) =
        subGN (K + 3) (prefixUG m) ++ subGN (K + 3) [uG m] := by
      rw [prefixUG_succ, subGN_append]
    have h1 : (subGN (K + 3) (prefixUG (m + 1))).length ≤ (subGN ((K + 3) + m) [false]).length := by
      rw [hbig, List.length_append]; omega
    have h2 : (subGN (K + 3) (prefixUG m)).length ≤ (subGN ((K + 3) + m) [false]).length := by
      rw [hbig, hsplit, List.length_append, List.length_append]; omega
    rw [prefixUG_eq ((K + 3) + m) _ h1, prefixUG_eq ((K + 3) + m) _ h2, hbig,
        List.take_append_of_le_length le_rfl, List.take_length, hsplit,
        List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length, lenG_append]
  have hS_zero : S 0 = 0 := by
    have h0 : subGN (K + 3) [] = [] := by
      induction (K + 3) with
      | zero => rfl
      | succ k ih => simp [subGN, subG, ih]
    simp [S, N, prefixUG, h0, YG_zero]
  have hS_le_mP : ∀ m : ℕ, S m ≤ (m : ℝ) * P := by
    intro m; induction m with
    | zero => simp [hS_zero]
    | succ m ih =>
      rw [hS_step m]
      have hstep_le : lenG D (subGN (K + 3) [uG m]) ≤ P := by
        cases uG m
        · exact le_max_left _ _
        · exact le_max_right _ _
      push_cast; linarith
  have hSab : ∀ m, S m ≤ a m := fun m => by
    dsimp only [a]; unfold lo1K; linarith [LaK_pos D K, RK_pos D K]
  have hab : ∀ m, a m ≤ b m := fun m => by dsimp only [b]; linarith
  have hbS : ∀ m, b m ≤ S (m + 1) := by
    intro m
    rw [hS_step m]
    obtain ⟨t, ht⟩ := subGN_K3 K (uG m)
    have hlen_ge : lenG D (subGN K VG) ≤ lenG D (subGN (K + 3) [uG m]) := by
      rw [ht, lenG_append]; linarith [lenG_nonneg D t]
    have hVG_len := lenG_VG_subGN D K
    dsimp only [b, a, w]; unfold lo1K RK
    linarith [LaK_pos D K, LbK_pos D K]
  have hsum := integral_ge_sum_sub hgc hg0 S a b hSab hab hbS n0
  have hn0M : (n0 : ℝ) * P ≤ M := by
    rw [hn0r]
    have : (⌊M / P⌋₊ : ℝ) * P ≤ M := by
      have := mul_le_mul_of_nonneg_right hfl2 hP.le
      rwa [div_mul_cancel₀ _ hP.ne'] at this
    linarith
  have hocc : ∀ m ∈ Finset.range n0, κ ^ 2 * DK ^ 2 / (2 * w) ≤ ∫ y in (a m)..(b m), g y := by
    intro m hm
    have hmn : m < n0 := Finset.mem_range.mp hm
    have hBm : N m + (subGN K VG).length ≤ B := by
      have hY_end := (occurrence_window_generic D K m).2 (subGN K VG).length le_rfl
      rw [List.take_length, YG_nat] at hY_end
      have hge := lenG_prefixUG_ge D (N m + (subGN K VG).length)
      have hSm_le : S m ≤ M := by
        have hm' : (m : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast le_of_lt hmn
        exact le_trans (hS_le_mP m) (le_trans (mul_le_mul_of_nonneg_right hm' hP.le) hn0M)
      have htot : ((N m + (subGN K VG).length : ℕ) : ℝ) * ellMin D ≤ (B : ℝ) * ellMin D := by
        linarith
      have hreal : ((N m + (subGN K VG).length : ℕ) : ℝ) ≤ (B : ℝ) :=
        le_of_mul_le_mul_right htot (ellMin_pos D)
      exact_mod_cast hreal
    have hpair := pair_lower (SvertG_continuous D (RK D K) B) (a m) (a m + w) (b m) w κ c rfl rfl hw
    have ha_eq : a m + w = S m + lo2K D K := by dsimp only [a, w]; unfold lo1K lo2K; ring
    have hb_eq : b m = S m + lo2K D K + LaK D K := by dsimp only [b, a, w]; unfold lo1K lo2K; ring
    have hwp := window_pair_generic D K m B hBm
    dsimp only at hwp
    have hlo : S m + lo1K D K + LaK D K = S m + lo2K D K := by unfold lo1K lo2K; ring
    have hwp' : (∫ y in (S m + lo2K D K)..(b m), SvertG D (RK D K) B y) -
        (∫ y in (a m)..(S m + lo2K D K), SvertG D (RK D K) B y) = DK := by
      rw [hb_eq]; dsimp only [a]
      change (∫ y in (S m + lo2K D K)..(S m + lo2K D K + LaK D K), SvertG D (RK D K) B y) -
          (∫ y in (S m + lo1K D K)..(S m + lo1K D K + LaK D K), SvertG D (RK D K) B y) = DK at hwp
      rw [hlo] at hwp
      exact hwp
    rw [ha_eq, hwp'] at hpair
    exact hpair
  have hsum_ge : (n0 : ℝ) * (κ ^ 2 * DK ^ 2 / (2 * w)) ≤ ∫ y in (S 0)..(S n0), g y := by
    have h1 := Finset.sum_le_sum hocc
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    exact le_trans h1 hsum
  have hSn0_le_M : S n0 ≤ M := le_trans (hS_le_mP n0) hn0M
  have hmono : ∫ y in (S 0)..(S n0), g y ≤ ∫ y in (-M)..M, g y := by
    rw [hS_zero]
    exact intervalIntegral.integral_mono_interval (μ := volume) (by linarith)
      (by
        have hnn : YG D 0 ≤ YG D (N n0 : ℤ) := (YG_strictMono D).monotone (Nat.cast_nonneg _)
        rwa [YG_zero] at hnn)
      hSn0_le_M (Filter.Eventually.of_forall hg0) (hgc.intervalIntegrable (-M) M)
  have hn0_ge : M / (2 * P) ≤ (n0 : ℝ) := by
    rw [hn0r, div_le_iff₀ (by positivity)]
    have h1 : M - 2 * P < ((⌊M / P⌋₊ : ℝ) - 1) * P := by
      have := mul_lt_mul_of_pos_right hfl hP
      rw [sub_mul, div_mul_cancel₀ _ hP.ne', one_mul] at this
      linarith
    nlinarith
  have hfac_nn : 0 ≤ κ ^ 2 * DK ^ 2 / (2 * w) := by positivity
  have htot : M / (2 * P) * (κ ^ 2 * DK ^ 2 / (2 * w)) ≤ ∫ y in (-M)..M, g y :=
    le_trans (mul_le_mul_of_nonneg_right hn0_ge hfac_nn) (le_trans hsum_ge hmono)
  have hfinal := mul_le_mul_of_nonneg_left htot (show (0 : ℝ) ≤ 1 / (2 * M) by positivity)
  have heq : 1 / (2 * M) * (M / (2 * P) * (κ ^ 2 * DK ^ 2 / (2 * w))) =
      κ ^ 2 * DK ^ 2 / (8 * P * w) := by
    field_simp [hM0.ne', hP.ne', hw.ne']; ring
  linarith

end

end TorquatoStillinger.Generic3D
