module

public import TorquatoStillinger.Pisot.BVRiemann
public import TorquatoStillinger.Pisot.PDVariance

@[expose] public section


/-!
# Period doubling: supertile recursion for the main vertical sum

For the level-`k` supertiles of `ωPD` (blocks `[2^k m, 2^k (m+1))`) let
`Ψ_k(m)` be their `ψ`-sum and `P_k(m) = Y(2^k m)` their base heights. Even supertiles all equal
the first one, so `P_k(2m+1) = P_k(2m) + H_k` with a constant `H_k`, and

  `J_k = J_{k+1} - E_k`,  `E_k = Σ_m Ψ_k(2m+1) · Hsh_{H_k}(P_{k+1}(m) - y)`

exactly (`JJ_step`). Only the last letter of a supertile depends on `m`, so `Ψ_k(2m+1)` and the
level-`(k+1)` steps are affine in the same letter `β_{k+1}(m) = [pdB (2^{k+1}(m+1))]`.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

/-! ### Content of supertiles -/

lemma ωPD_content (K : ℕ) (m : ℤ) (l : ℕ) (hl : l + 1 < 2 ^ K) : ωPD (2 ^ K * m + l) = ωPD l := by
  unfold ωPD
  have hpos : (0 : ℤ) < 2 ^ K := pow_pos (by norm_num) K
  have h1 : (0 : ℤ) < (l : ℤ) + 1 := by positivity
  have h2 : (l : ℤ) + 1 < 2 ^ K := by exact_mod_cast hl
  have h := pdB_shift K ((l : ℤ) + 1) m (by
    rintro ⟨c, hc⟩
    rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · nlinarith
    · subst hc0; simp at hc; omega
    · nlinarith)
  rw [show 2 ^ K * m + (l : ℤ) + 1 = (l : ℤ) + 1 + 2 ^ K * m by ring, h]

/-- Windows inside one supertile: all letters but the last are those of the first supertile. -/
lemma window_split (f : Bool → ℝ) (K : ℕ) (m : ℤ) (o n : ℕ) (h : o + n = 2 ^ K) (hn : 1 ≤ n) :
    ∑ l ∈ range n, f (ωPD (2 ^ K * m + (o + l : ℕ))) =
      ∑ l ∈ range (n - 1), f (ωPD ((o + l : ℕ) : ℤ)) + f (pdB (2 ^ K * (m + 1))) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ, show n' + 1 - 1 = n' by omega]
  congr 1
  · apply sum_congr rfl; intro l hl; rw [mem_range] at hl
    rw [ωPD_content K m (o + l) (by omega)]
  · unfold ωPD; congr 1
    have : ((o + n' : ℕ) : ℤ) + 1 = 2 ^ K := by
      have : o + n' + 1 = 2 ^ K := by omega
      exact_mod_cast this
    rw [add_assoc, this]; ring

/-! ### Supertile quantities -/

def psP (x : Bool) : ℝ := psiL lamPD x

/-- `ψ`-sum of the level-`k` supertile `m`. -/
def Psk (k : ℕ) (m : ℤ) : ℝ := ∑ l ∈ range (2 ^ k), psP (ωPD (2 ^ k * m + l))

/-- Base height of the level-`k` supertile `m`. -/
def Pk (k : ℕ) (m : ℤ) : ℝ := blockBaseY ωPD (2 ^ k * m)

/-- Height of the first level-`k` supertile. -/
def Hk (k : ℕ) : ℝ := blockBaseY ωPD (2 ^ k)

/-- The varying last letter of the level-`K` supertile `m`. -/
def bet (K : ℕ) (m : ℤ) : ℝ := if pdB (2 ^ K * (m + 1)) then 1 else 0

lemma bet_01 (K : ℕ) (m : ℤ) : bet K m = 0 ∨ bet K m = 1 := by unfold bet; split_ifs <;> simp

lemma psP_letter (x : Bool) : psP x = psP false + dPsi * (if x then 1 else 0) := psiL_pd_letter x

lemma height_letter (x : Bool) : blockHeight x = hA + (hB - hA) * (if x then 1 else 0) := by
  cases x <;> simp [blockHeight] <;> rfl

lemma Hk_eq (k : ℕ) : Hk k = ∑ l ∈ range (2 ^ k), blockHeight (ωPD l) := by
  unfold Hk
  have := bbY_add_sum ωPD 0 (2 ^ k)
  simp only [zero_add, blockBaseY_zero] at this
  rw [show ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k by push_cast; ring] at this
  rw [this]

lemma Pk_succ (K : ℕ) (m : ℤ) :
    Pk K (m + 1) = Pk K m + ∑ l ∈ range (2 ^ K), blockHeight (ωPD (2 ^ K * m + l)) := by
  unfold Pk
  have := bbY_add_sum ωPD (2 ^ K * m) (2 ^ K)
  rw [show (2 : ℤ) ^ K * m + ((2 ^ K : ℕ) : ℤ) = 2 ^ K * (m + 1) by push_cast; ring] at this
  exact this

lemma Pk_even (k : ℕ) (m : ℤ) : Pk k (2 * m) = Pk (k + 1) m := by
  unfold Pk; congr 1; ring

lemma Pk_odd (k : ℕ) (m : ℤ) : Pk k (2 * m + 1) = Pk (k + 1) m + Hk k := by
  have e : Pk k (2 * m + 1) = Pk k (2 * m) + ∑ l ∈ range (2 ^ k), blockHeight (ωPD (2 ^ k * (2 * m) + l)) :=
    Pk_succ k (2 * m)
  rw [e, Pk_even, Hk_eq]
  congr 1
  apply sum_congr rfl; intro l hl; rw [mem_range] at hl
  rw [show (2 : ℤ) ^ k * (2 * m) + l = 2 ^ (k + 1) * m + l by ring,
    ωPD_content (k + 1) m l (by rw [pow_succ]; omega)]

lemma Psk_split (k : ℕ) (m : ℤ) : Psk (k + 1) m = Psk k (2 * m) + Psk k (2 * m + 1) := by
  unfold Psk
  rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ]; ring, sum_range_add]
  congr 1
  · apply sum_congr rfl; intro l _
    congr 2; push_cast; ring
  · apply sum_congr rfl; intro l _
    congr 2; push_cast; ring

/-! ### The exact recursion -/

def JJ (R y : ℝ) (k : ℕ) (m0 : ℤ) (W : ℕ) : ℝ :=
  ∑ j ∈ range W, Psk k (m0 + j) * chordLen R (Pk k (m0 + j) - y)

def EE (R y : ℝ) (k : ℕ) (m0 : ℤ) (W : ℕ) : ℝ :=
  ∑ j ∈ range W, Psk k (2 * (m0 + j) + 1) * Hsh R (Hk k) (Pk (k + 1) (m0 + j) - y)

theorem JJ_step (R y : ℝ) (k : ℕ) (m0 : ℤ) (W : ℕ) :
    JJ R y k (2 * m0) (2 * W) = JJ R y (k + 1) m0 W - EE R y k m0 W := by
  unfold JJ EE
  rw [sum_range_two_mul, ← sum_sub_distrib]
  apply sum_congr rfl; intro j _
  rw [show 2 * m0 + ((2 * j : ℕ) : ℤ) = 2 * (m0 + j) by push_cast; ring,
    show 2 * m0 + ((2 * j + 1 : ℕ) : ℤ) = 2 * (m0 + j) + 1 by push_cast; ring,
    Psk_split, Pk_even, Pk_odd]
  unfold Hsh
  rw [show Pk (k + 1) (m0 + ↑j) + Hk k - y = Pk (k + 1) (m0 + ↑j) - y + Hk k by ring]
  ring

/-- Level-`k` aligned sum. -/
def FF (R y : ℝ) (K : ℕ) (m0 : ℤ) (W : ℕ) (k : ℕ) : ℝ := JJ R y k (2 ^ (K - k) * m0) (2 ^ (K - k) * W)

theorem FF_telescope (R y : ℝ) (K : ℕ) (m0 : ℤ) (W : ℕ) :
    FF R y K m0 W 0 = FF R y K m0 W K -
      ∑ k ∈ range K, EE R y k (2 ^ (K - (k + 1)) * m0) (2 ^ (K - (k + 1)) * W) := by
  have hstep : ∀ k < K, FF R y K m0 W (k + 1) - FF R y K m0 W k =
      EE R y k (2 ^ (K - (k + 1)) * m0) (2 ^ (K - (k + 1)) * W) := by
    intro k hk
    unfold FF
    have e : K - k = K - (k + 1) + 1 := by omega
    rw [e, pow_succ, show (2 : ℤ) ^ (K - (k + 1)) * 2 * m0 = 2 * (2 ^ (K - (k + 1)) * m0) by push_cast; ring,
      show 2 ^ (K - (k + 1) + 1) * W = 2 * (2 ^ (K - (k + 1)) * W) by ring, JJ_step]
    ring
  rw [← sum_congr rfl (fun k hk => hstep k (mem_range.mp hk)), sum_range_sub (FF R y K m0 W)]
  ring

lemma FF_zero (R y : ℝ) (K : ℕ) (m0 : ℤ) (W : ℕ) :
    FF R y K m0 W 0 = ∑ j ∈ range (2 ^ K * W),
      psiL lamPD (ωPD (2 ^ K * m0 + j)) * chordLen R (blockBaseY ωPD (2 ^ K * m0 + j) - y) := by
  unfold FF JJ Psk Pk psP
  simp

/-! ### Affine forms in the last letter -/

def cK (k : ℕ) : ℝ := ∑ l ∈ range (2 ^ k - 1), psP (ωPD ((2 ^ k + l : ℕ) : ℤ)) + psP false

lemma Psk_odd_form (k : ℕ) (m : ℤ) : Psk k (2 * m + 1) = cK k + dPsi * bet (k + 1) m := by
  unfold Psk
  have := window_split psP (k + 1) m (2 ^ k) (2 ^ k) (by rw [pow_succ]; ring) Nat.one_le_two_pow
  have e : ∀ l : ℕ, (2 : ℤ) ^ k * (2 * m + 1) + l = 2 ^ (k + 1) * m + ((2 ^ k + l : ℕ) : ℤ) := by
    intro l; push_cast; ring
  simp only [e]
  rw [this, psP_letter (pdB _)]
  unfold cK bet; ring

def sK (k : ℕ) : ℝ := ∑ l ∈ range (2 ^ (k + 1) - 1), blockHeight (ωPD ((0 + l : ℕ) : ℤ)) + hA

lemma Pk_step_form (k : ℕ) (m : ℤ) :
    Pk (k + 1) (m + 1) - Pk (k + 1) m = sK k + (hB - hA) * bet (k + 1) m := by
  rw [Pk_succ]
  have := window_split blockHeight (k + 1) m 0 (2 ^ (k + 1)) (by ring) Nat.one_le_two_pow
  simp only [zero_add] at this
  have e : ∀ l : ℕ, (2 : ℤ) ^ (k + 1) * m + l = 2 ^ (k + 1) * m + ((l : ℕ) : ℤ) := fun l => rfl
  rw [this, height_letter (pdB _)]
  unfold sK bet; simp only [zero_add]; ring

/-! ### Uniform bounds on supertile sums -/

lemma bcnt_one_pow_succ (k : ℕ) : bcnt 1 (2 ^ (k + 1)) = 2 ^ k - bcnt 1 (2 ^ k) := by
  unfold bcnt
  have hs := sum_split_parity (fun i => if pdB i then (1 : ℝ) else 0) 1 (2 ^ (k + 1))
  have e1 : (2 ^ (k + 1) + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
  have e2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
  rw [e1, e2] at hs
  rw [hs]
  have h1 : ∀ j : ℕ, (if pdB (1 + 2 * (j : ℤ)) then (1 : ℝ) else 0) = 0 := by
    intro j; rw [pdB_odd _ (by omega)]; simp
  have h2 : ∀ j : ℕ, (if pdB (1 + 1 + 2 * (j : ℤ)) then (1 : ℝ) else 0) =
      1 - (if pdB (1 + (j : ℤ)) then 1 else 0) := by
    intro j; rw [show (1 : ℤ) + 1 + 2 * j = 2 * (1 + j) by ring, pdB_two_mul _ (by omega)]
    cases pdB (1 + (j : ℤ)) <;> simp
  simp only [h1, h2, sum_const_zero, zero_add, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast; ring

lemma bcnt_one_pow (k : ℕ) : |bcnt 1 (2 ^ k) - ((2 ^ k : ℕ) : ℝ) / 3| = 1 / 3 := by
  induction k with
  | zero =>
    unfold bcnt; rw [pow_zero, sum_range_one]
    simp only [Nat.cast_zero, add_zero]; rw [pdB_odd 1 (by norm_num)]; norm_num
  | succ k ih =>
    rw [bcnt_one_pow_succ]
    have : (2 : ℝ) ^ k - bcnt 1 (2 ^ k) - ((2 ^ (k + 1) : ℕ) : ℝ) / 3 =
        -(bcnt 1 (2 ^ k) - ((2 ^ k : ℕ) : ℝ) / 3) := by push_cast; ring
    rw [this, abs_neg, ih]

lemma abs_psP_sub (x x' : Bool) : |psP x - psP x'| ≤ dPsi := by
  have hd := dPsi_pos
  have e : psP x - psP x' = dPsi * ((if x then 1 else 0) - (if x' then 1 else 0)) := by
    rw [psP_letter x, psP_letter x']; ring
  have h1 : |(if x then (1 : ℝ) else 0) - (if x' then 1 else 0)| ≤ 1 := by
    cases x <;> cases x' <;> norm_num
  rw [e, abs_mul, abs_of_pos hd]
  calc _ ≤ dPsi * 1 := mul_le_mul_of_nonneg_left h1 hd.le
    _ = dPsi := mul_one _

lemma Psk_form (k : ℕ) (m : ℤ) :
    Psk k m = ∑ l ∈ range (2 ^ k - 1), psP (ωPD ((0 + l : ℕ) : ℤ)) + psP (pdB (2 ^ k * (m + 1))) := by
  have := window_split psP k m 0 (2 ^ k) (by ring) Nat.one_le_two_pow
  unfold Psk
  rw [← this]
  apply sum_congr rfl; intro l _; simp

lemma Psk_zero_bound (k : ℕ) : |Psk k 0| ≤ dPsi / 3 := by
  have e : Psk k 0 = ∑ l ∈ range (2 ^ k), psiL lamPD (ωPD (0 + l)) := by
    unfold Psk psP; simp
  rw [e, psi_window_pd, abs_mul, abs_of_pos dPsi_pos]
  have h := bcnt_one_pow k
  rw [show (0 : ℤ) + 1 = 1 by norm_num, h]; linarith

lemma Psk_bound (k : ℕ) (m : ℤ) : |Psk k m| ≤ 4 / 3 * dPsi := by
  have h0 := Psk_zero_bound k
  have hd : Psk k m - Psk k 0 = psP (pdB (2 ^ k * (m + 1))) - psP (pdB (2 ^ k * (0 + 1))) := by
    rw [Psk_form k m, Psk_form k 0]; ring
  have h1 := abs_psP_sub (pdB (2 ^ k * (m + 1))) (pdB (2 ^ k * (0 + 1)))
  rw [← hd] at h1
  have := abs_sub_abs_le_abs_sub (Psk k m) (Psk k 0)
  linarith

lemma bet_abs_le (K : ℕ) (m : ℤ) : |bet K m| ≤ 1 := by
  rcases bet_01 K m with h | h <;> rw [h] <;> norm_num

lemma cK_bound (k : ℕ) : |cK k| ≤ 7 / 3 * dPsi := by
  have e := Psk_odd_form k 0
  have hb := Psk_bound k (2 * 0 + 1)
  have h1 : |dPsi * bet (k + 1) 0| ≤ dPsi := by
    rw [abs_mul, abs_of_pos dPsi_pos]
    exact le_trans (mul_le_mul_of_nonneg_left (bet_abs_le _ _) dPsi_pos.le) (by rw [mul_one])
  have : cK k = Psk k (2 * 0 + 1) - dPsi * bet (k + 1) 0 := by rw [e]; ring
  rw [this]
  calc _ ≤ |Psk k (2 * 0 + 1)| + |dPsi * bet (k + 1) 0| := abs_sub _ _
    _ ≤ _ := by linarith

/-! ### Height bounds -/

lemma sum_height_bounds (f : ℕ → Bool) (n : ℕ) :
    (n : ℝ) * hA ≤ ∑ l ∈ range n, blockHeight (f l) ∧ ∑ l ∈ range n, blockHeight (f l) ≤ (n : ℝ) * hB := by
  constructor
  · calc (n : ℝ) * hA = ∑ _l ∈ range n, hA := by simp
      _ ≤ _ := sum_le_sum fun l _ => hA_le_blockHeight _
  · calc _ ≤ ∑ _l ∈ range n, hB := sum_le_sum fun l _ => blockHeight_le_hB _
      _ = (n : ℝ) * hB := by simp

lemma Hk_bounds (k : ℕ) : (2 : ℝ) ^ k * hA ≤ Hk k ∧ Hk k ≤ (2 : ℝ) ^ k * hB := by
  rw [Hk_eq]
  have := sum_height_bounds (fun l => ωPD l) (2 ^ k)
  push_cast at this; exact this

lemma sK_bounds (k : ℕ) : (2 : ℝ) ^ (k + 1) * hA ≤ sK k ∧ sK k + (hB - hA) ≤ (2 : ℝ) ^ (k + 1) * hB := by
  unfold sK
  have := sum_height_bounds (fun l => ωPD ((0 + l : ℕ) : ℤ)) (2 ^ (k + 1) - 1)
  beta_reduce at this
  have hc : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) = 2 ^ (k + 1) - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [hc] at this
  have hab := hA_lt_hB
  constructor <;> nlinarith [this.1, this.2]

lemma Pk_step_bounds (K : ℕ) (m : ℤ) :
    (2 : ℝ) ^ K * hA ≤ Pk K (m + 1) - Pk K m ∧ Pk K (m + 1) - Pk K m ≤ (2 : ℝ) ^ K * hB := by
  rw [Pk_succ]
  have := sum_height_bounds (fun l => ωPD (2 ^ K * m + l)) (2 ^ K)
  push_cast at this
  constructor <;> linarith [this.1, this.2]

/-! ### Discrepancy of the last letters -/

lemma pdB_pow_mul (K : ℕ) (u : ℤ) (hu : u ≠ 0) :
    pdB (2 ^ K * u) = if K % 2 = 1 then !pdB u else pdB u := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hne : (2 : ℤ) ^ K * u ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hu
    rw [show (2 : ℤ) ^ (K + 1) * u = 2 * (2 ^ K * u) by ring, pdB_two_mul _ hne, ih]
    rcases Nat.mod_two_eq_zero_or_one K with h | h
    · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_pos h, if_neg (by omega), Bool.not_not]

def betb (K : ℕ) : ℝ := if K % 2 = 1 then 2 / 3 else 1 / 3

lemma betb_bounds (K : ℕ) : 0 ≤ betb K ∧ betb K ≤ 1 := by
  unfold betb; split_ifs <;> norm_num

lemma bet_window (K : ℕ) (m1 : ℤ) (n k' : ℕ) (hn : n ≤ 2 ^ k') :
    |∑ j ∈ range n, (bet K (m1 + j) - betb K)| ≤ 4 / 3 * k' + 2 := by
  have hd := bcnt_disc k' n hn (m1 + 1)
  set ind : ℤ → ℝ := fun u => if pdB u then 1 else 0 with hind
  have hbc : bcnt (m1 + 1) n = ∑ j ∈ range n, ind (m1 + 1 + j) := rfl
  rcases Nat.mod_two_eq_zero_or_one K with hK | hK
  · -- even level: `bet = ind`
    have hb : betb K = 1 / 3 := by unfold betb; rw [if_neg (by omega)]
    have e : ∀ j : ℕ, bet K (m1 + j) = ind (m1 + 1 + j) := by
      intro j
      unfold bet
      by_cases hu : m1 + j + 1 = 0
      · rw [show m1 + (j : ℤ) + 1 = 0 from hu, mul_zero, show m1 + 1 + (j : ℤ) = 0 by omega]
      · rw [pdB_pow_mul K _ hu, if_neg (show ¬ (K % 2 = 1) by omega),
          show m1 + 1 + (j : ℤ) = m1 + j + 1 by ring]
    rw [sum_congr rfl (fun j _ => by rw [e j, hb]), sum_sub_distrib, ← hbc]
    simp only [sum_const, card_range, nsmul_eq_mul]
    rw [show (n : ℝ) * (1 / 3) = n / 3 by ring]; linarith
  · -- odd level: `bet = 1 - ind - [u = 0]`
    have hb : betb K = 2 / 3 := by unfold betb; rw [if_pos hK]
    set Z : ℕ → ℝ := fun j => if m1 + 1 + (j : ℤ) = 0 then 1 else 0 with hZ
    have e : ∀ j : ℕ, bet K (m1 + j) = 1 - ind (m1 + 1 + j) - Z j := by
      intro j
      unfold bet
      by_cases hu : m1 + j + 1 = 0
      · have hu' : m1 + 1 + (j : ℤ) = 0 := by omega
        simp only [hZ, hind, hu', if_true]
        rw [show m1 + (j : ℤ) + 1 = 0 from hu, mul_zero, pdB_zero]; norm_num
      · have hu' : ¬ (m1 + 1 + (j : ℤ) = 0) := by omega
        simp only [hZ, hind, hu', if_false]
        rw [pdB_pow_mul K _ hu, if_pos hK, show m1 + 1 + (j : ℤ) = m1 + j + 1 by ring]
        cases pdB (m1 + ↑j + 1) <;> norm_num
    have e2 : ∀ j : ℕ, bet K (m1 + j) - betb K = (1 / 3 - ind (m1 + 1 + j)) - Z j := by
      intro j; rw [e j, hb]; ring
    rw [sum_congr rfl (fun j _ => e2 j), sum_sub_distrib, sum_sub_distrib, ← hbc]
    simp only [sum_const, card_range, nsmul_eq_mul]
    have hZ0 : 0 ≤ ∑ j ∈ range n, Z j := sum_nonneg fun j _ => by simp only [hZ]; split_ifs <;> norm_num
    have hZ1 : ∑ j ∈ range n, Z j ≤ 1 := by
      simp only [hZ]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have : ((range n).filter (fun j : ℕ => m1 + 1 + (j : ℤ) = 0)).card ≤ 1 := by
        apply Finset.card_le_one.mpr; intro x hx w hw; simp only [mem_filter] at hx hw; omega
      exact_mod_cast this
    rw [abs_le] at hd ⊢
    constructor <;> nlinarith [hd.1, hd.2]

/-! ### One level -/

set_option maxHeartbeats 2000000 in
theorem EE_bound (R y : ℝ) (hR : 0 < R) (K k : ℕ) (hk : k < K) (m1 : ℤ) (N : ℕ) (hN : N ≤ 2 ^ (K - k + 3))
    (hΔR : Hk k < R) (ht0 : Pk (k + 1) m1 - y ≤ -R) (htN : R ≤ Pk (k + 1) (m1 + N) - y) :
    |EE R y k m1 N| ≤ (71 + 11 * ((K : ℝ) - k)) * dPsi * ((2 / L) * Real.sqrt (4 * R * Hk k)) := by
  have hL := L_pos; have hAp := hA_pos; have hBp := hB_pos; have hAB := hA_lt_hB
  have h23 := two_hB_lt_three_hA
  have hdp := dPsi_pos
  obtain ⟨hHk1, hHk2⟩ := Hk_bounds k
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hpk : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have hΔ : 0 < Hk k := by nlinarith
  obtain ⟨hs1, hs2⟩ := sK_bounds k
  have hsp : 0 < sK k := by nlinarith
  set Δ := Hk k
  set G := (2 / L) * Real.sqrt (4 * R * Δ) with hG
  have hG0 : 0 ≤ G := by positivity
  -- rewrite `EE` in the affine form
  set t : ℕ → ℝ := fun j => Pk (k + 1) (m1 + j) - y with ht
  set β : ℕ → ℝ := fun j => bet (k + 1) (m1 + j) with hβ
  have eE : EE R y k m1 N = ∑ j ∈ range N, (cK k + dPsi * β j) * Hsh R Δ (t j) := by
    unfold EE; apply sum_congr rfl; intro j _
    rw [Psk_odd_form]
  have hstep : ∀ j < N, t (j + 1) - t j = sK k + (hB - hA) * β j := by
    intro j _
    simp only [ht, hβ]
    rw [show m1 + ((j + 1 : ℕ) : ℤ) = m1 + j + 1 by push_cast; ring, ← Pk_step_form]; ring
  set T := 4 / 3 * ((K - k + 3 : ℕ) : ℝ) + 2 with hT
  have hTeq : T = 4 / 3 * ((K : ℝ) - k) + 6 := by
    rw [hT, Nat.cast_add, Nat.cast_sub hk.le]; push_cast; ring
  have hTw : ∀ n ≤ N, |∑ j ∈ range n, (β j - betb (k + 1))| ≤ T := by
    intro n hn
    exact bet_window (k + 1) m1 n (K - k + 3) (le_trans hn hN)
  obtain ⟨hb0, hb1⟩ := betb_bounds (k + 1)
  have hcast0 : t 0 = Pk (k + 1) m1 - y := by simp [ht]
  have hmain := level_sum_bound hR hΔ hΔR t β N (cK k) dPsi (sK k) (hB - hA) (betb (k + 1)) T
    (fun j => bet_01 _ _) hsp (by linarith) hb0 hb1 hstep hTw (by rw [hcast0]; exact ht0)
    (by simpa [ht] using htN)
  rw [eE]
  refine le_trans hmain ?_
  -- constants
  have hVbb := hVb_le hR hΔ hΔR
  have hVb0 : 0 ≤ hVb R Δ := by have := hU_range hR hΔ hΔR 0; linarith
  have hVbG : hVb R Δ ≤ 2 * G := by
    refine le_trans hVbb ?_
    rw [hG]
    have : Real.sqrt (2 * (R + Δ) * Δ) ≤ Real.sqrt (4 * R * Δ) := Real.sqrt_le_sqrt (by nlinarith)
    have : 0 ≤ 2 / L := by positivity
    nlinarith
  have hsqG : (2 / L) * Real.sqrt (2 * R * Δ) ≤ G := by
    rw [hG]; apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (by positivity)
  have hce : |cK k + dPsi * betb (k + 1)| ≤ 10 / 3 * dPsi := by
    have := cK_bound k
    calc _ ≤ |cK k| + |dPsi * betb (k + 1)| := abs_add_le _ _
      _ ≤ 7 / 3 * dPsi + dPsi := by
          rw [abs_mul, abs_of_pos hdp, abs_of_nonneg hb0]; nlinarith
      _ = _ := by ring
  set den := sK k + (hB - hA) * betb (k + 1) with hden_def
  have hden : 2 * 2 ^ k * hA ≤ den := by
    have : 0 ≤ (hB - hA) * betb (k + 1) := mul_nonneg (by linarith) hb0
    rw [← hpk]; linarith
  have hden0 : 0 < den := by nlinarith
  set X := |cK k + dPsi * betb (k + 1)| / den with hX
  have hX0 : 0 ≤ X := by positivity
  have hXden : X * den ≤ 10 / 3 * dPsi := by
    rw [hX, div_mul_cancel₀ _ (ne_of_gt hden0)]; exact hce
  have hXa : X * (2 * 2 ^ k * hA) ≤ 10 / 3 * dPsi :=
    le_trans (mul_le_mul_of_nonneg_left hden hX0) hXden
  have hXΔ : X * Δ ≤ 5 / 2 * dPsi := by
    have b : Δ ≤ 3 / 4 * (2 * 2 ^ k * hA) := by nlinarith
    have c := mul_le_mul_of_nonneg_left b hX0
    nlinarith
  have hXs : X * (sK k + (hB - hA)) ≤ 5 * dPsi := by
    have b : sK k + (hB - hA) ≤ 3 / 2 * (2 * 2 ^ k * hA) := by rw [hpk] at hs2; nlinarith
    have c := mul_le_mul_of_nonneg_left b hX0
    nlinarith
  have hXd : X * (hB - hA) ≤ dPsi := by
    have b : hB - hA ≤ 1 / 4 * (2 * 2 ^ k * hA) := by nlinarith
    have c := mul_le_mul_of_nonneg_left b hX0
    nlinarith
  have hT0 : 0 ≤ T := by rw [hTeq]; have : (k : ℝ) < K := by exact_mod_cast hk
                         linarith
  have t1 : X * (Δ * ((2 / L) * Real.sqrt (2 * R * Δ)) + (sK k + (hB - hA)) * (2 * hVb R Δ)) ≤
      (5 / 2 + 20) * dPsi * G := by
    have a1 : X * (Δ * ((2 / L) * Real.sqrt (2 * R * Δ))) ≤ 5 / 2 * dPsi * G := by
      calc _ = (X * Δ) * ((2 / L) * Real.sqrt (2 * R * Δ)) := by ring
        _ ≤ (5 / 2 * dPsi) * G := mul_le_mul hXΔ hsqG (by positivity) (by positivity)
    have a2 : X * ((sK k + (hB - hA)) * (2 * hVb R Δ)) ≤ 5 * dPsi * (4 * G) := by
      calc _ = (X * (sK k + (hB - hA))) * (2 * hVb R Δ) := by ring
        _ ≤ (5 * dPsi) * (4 * G) := mul_le_mul hXs (by linarith) (by positivity) (by positivity)
    nlinarith
  have t2 : (|dPsi| + X * (hB - hA)) * (T * (2 * hVb R Δ)) ≤ 2 * dPsi * (T * (4 * G)) := by
    rw [abs_of_pos hdp]
    apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by linarith) hT0)
      (by positivity) (by positivity)
  have hfinal : (5 / 2 + 20) * dPsi * G + 2 * dPsi * (T * (4 * G)) ≤
      (71 + 11 * ((K : ℝ) - k)) * dPsi * G := by
    rw [hTeq]
    have hkK : (0 : ℝ) ≤ (K : ℝ) - k := by have : (k : ℝ) < K := by exact_mod_cast hk
                                           linarith
    have := mul_nonneg (mul_nonneg hdp.le hG0) hkK
    nlinarith [mul_nonneg hdp.le hG0]
  calc _ ≤ (5 / 2 + 20) * dPsi * G + 2 * dPsi * (T * (4 * G)) := add_le_add t1 t2
    _ ≤ _ := hfinal

end

end TorquatoStillinger
