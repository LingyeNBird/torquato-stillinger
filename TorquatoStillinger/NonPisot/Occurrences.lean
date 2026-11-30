module

public import TorquatoStillinger.NonPisot.Certificates

@[expose] public section


/-!
# Occurrences of the certificate words with bounded gaps

Every level-5 supertile `σ⁵(x)` contains `w₊` at offset `8` and `w₋` at offset `31`.
Hence `w±` occurs in `uSeq` at letter `t_q = |σ⁵(u[0,q))| + o` for every `q`, with
`t_{q+1} ≥ t_q + |w|` and `t_q ≤ 181 (q + 1)`. At level `j`, `σ^j(w)` occurs at block
`s = |σ^j(u[0,t_q))|`, whose height is `Σ_{c ∈ u[0,t_q)} ℓ_j(c)`.
-/

namespace TorquatoStillinger

noncomputable section

/-- `w₊ = aabbbbabbbbabbbbabbbbabbbbaa`. -/
def wPlus : List Bool :=
  [false, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true,
   false, true, true, true, true, false, true, true, true, true, false, false]

/-- `w₋ = bbbaaaaabbbbaaaaabbbb`. -/
def wMinus : List Bool :=
  [true, true, true, false, false, false, false, false, true, true, true, true, false, false, false,
   false, false, true, true, true, true]

lemma substN5_len_le (x : Bool) : (substN 5 [x]).length ≤ 181 := by cases x <;> decide +kernel

lemma wPlus_in (x : Bool) : ∀ l < wPlus.length, (substN 5 [x]).getD (8 + l) false = wPlus.getD l false := by
  cases x <;> decide +kernel

lemma wPlus_fit (x : Bool) : 8 + wPlus.length ≤ (substN 5 [x]).length := by cases x <;> decide +kernel

lemma wMinus_in (x : Bool) : ∀ l < wMinus.length, (substN 5 [x]).getD (31 + l) false = wMinus.getD l false := by
  cases x <;> decide +kernel

lemma wMinus_fit (x : Bool) : 31 + wMinus.length ≤ (substN 5 [x]).length := by cases x <;> decide +kernel

/-- Start of the `q`-th level-5 supertile of `u`. -/
def st5 (q : ℕ) : ℕ := (substN 5 (uPrefix q)).length

lemma st5_succ (q : ℕ) : st5 (q + 1) = st5 q + (substN 5 [uSeq q]).length := by
  unfold st5; rw [uPrefix_succ, substN_append, List.length_append]

lemma st5_le (q : ℕ) : st5 q ≤ 181 * q := by
  induction q with
  | zero => simp [st5, uPrefix, substN_nil]
  | succ q ih => rw [st5_succ]; have := substN5_len_le (uSeq q); omega

section Generic

variable (w : List Bool) (o : ℕ)
  (hin : ∀ x : Bool, ∀ l < w.length, (substN 5 [x]).getD (o + l) false = w.getD l false)
  (hfit : ∀ x : Bool, o + w.length ≤ (substN 5 [x]).length)

/-- Letter position of the `q`-th occurrence. -/
def tq (q : ℕ) : ℕ := st5 q + o

include hin hfit in
lemma occ_letter (q : ℕ) : ∀ l < w.length, uSeq (tq o q + l) = w.getD l false := by
  intro l hl
  have h := occurrence_substN 5 q [uSeq q] (fun l' hl' => by
    have : l' = 0 := by simp only [List.length_singleton] at hl'; omega
    subst this; simp) (o + l)
    (by have := hfit (uSeq q); omega)
  unfold tq st5
  rw [show (substN 5 (uPrefix q)).length + o + l = (substN 5 (uPrefix q)).length + (o + l) by omega, h,
    hin (uSeq q) l hl]

include hfit in
lemma tq_succ_ge (q : ℕ) : tq o q + w.length ≤ tq o (q + 1) := by
  unfold tq; rw [st5_succ]; have := hfit (uSeq q); omega

lemma tq_le (hfit' : o ≤ 181) (q : ℕ) : tq o q ≤ 181 * (q + 1) := by
  unfold tq; have := st5_le q; nlinarith

end Generic

/-! ### Level-`j` block positions -/

/-- Block index of `σ^j(u[0,t))`'s end. -/
def sj (j t : ℕ) : ℕ := (substN j (uPrefix t)).length

lemma uPrefix_sj (j t : ℕ) : uPrefix (sj j t) = substN j (uPrefix t) := by
  apply List.ext_getElem (by simp [uPrefix_length, sj])
  intro i h1 h2
  have e : (uPrefix (sj j t))[i] = uSeq i := by simp [uPrefix]
  rw [e, uSeq_substN_prefix j t i h2, List.getD_eq_getElem _ _ h2]

lemma blockBaseY_omegaSub_nat (n : ℕ) : blockBaseY omegaSub (n : ℤ) = wsum blockHeight (uPrefix n) := by
  have h := blockBaseY_add_sum omegaSub 0 n
  rw [zero_add, blockBaseY_zero, zero_add] at h
  rw [h, wsum_eq_sum, uPrefix_length]
  apply Finset.sum_congr rfl; intro i hi
  rw [zero_add, omegaSub_nat]
  simp only [uPrefix]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

lemma Y_sj (j t : ℕ) : blockBaseY omegaSub (sj j t : ℤ) = wsum (ellLen j) (uPrefix t) := by
  rw [blockBaseY_omegaSub_nat, uPrefix_sj, wsum_substN]; rfl

lemma ellLen_nonneg (j : ℕ) (x : Bool) : 0 ≤ ellLen j x := by
  unfold ellLen; unfold wsum
  apply List.sum_nonneg; intro z hz
  simp only [List.mem_map] at hz
  obtain ⟨c, _, rfl⟩ := hz; exact le_of_lt (blockHeight_pos c)

lemma wsum_le_len_mul (f : Bool → ℝ) (C : ℝ) (hf : ∀ c, f c ≤ C) (l : List Bool) :
    wsum f l ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons x l ih => rw [wsum_cons, List.length_cons]; push_cast; linarith [hf x]

lemma Y_sj_le (j t : ℕ) :
    blockBaseY omegaSub (sj j t : ℤ) ≤ t * (ellLen j false + ellLen j true) := by
  rw [Y_sj]
  have := wsum_le_len_mul (ellLen j) (ellLen j false + ellLen j true)
    (fun c => by cases c <;> linarith [ellLen_nonneg j false, ellLen_nonneg j true]) (uPrefix t)
  rwa [uPrefix_length] at this

lemma Y_sj_nonneg (j t : ℕ) : 0 ≤ blockBaseY omegaSub (sj j t : ℤ) := by
  rw [Y_sj]; unfold wsum
  apply List.sum_nonneg; intro z hz
  simp only [List.mem_map] at hz
  obtain ⟨c, _, rfl⟩ := hz; exact ellLen_nonneg j c

/-- Occurrence at letter `t` gives `σ^j(w)` at block `sj j t`. -/
lemma occ_block (j t : ℕ) (w : List Bool) (hw : ∀ l < w.length, uSeq (t + l) = w.getD l false) :
    ∀ i < (substN j w).length, omegaSub ((sj j t : ℤ) + i) = (substN j w).getD i false := by
  intro i hi
  rw [show (sj j t : ℤ) + i = ((sj j t + i : ℕ) : ℤ) by push_cast; ring, omegaSub_nat]
  exact occurrence_substN j t w hw i hi

lemma sj_mono (j : ℕ) {t t' : ℕ} (h : t ≤ t') : sj j t ≤ sj j t' := by
  unfold sj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [uPrefix_add, substN_append, List.length_append]; omega

lemma sj_add (j t : ℕ) (w : List Bool) (hw : ∀ l < w.length, uSeq (t + l) = w.getD l false) :
    sj j (t + w.length) = sj j t + (substN j w).length := by
  unfold sj
  have hpre : uPrefix (t + w.length) = uPrefix t ++ w := by
    rw [uPrefix_add]; congr 1
    apply List.ext_getElem (by simp)
    intro l h1 _
    simp only [List.getElem_ofFn]
    rw [hw l (by simpa using h1), List.getD_eq_getElem _ _ (by simpa using h1)]
  rw [hpre, substN_append, List.length_append]

/-- Height of the occurrence region `σ^j(w)`. -/
lemma Y_occ_end (j t : ℕ) (w : List Bool) (hw : ∀ l < w.length, uSeq (t + l) = w.getD l false) :
    blockBaseY omegaSub ((sj j t : ℤ) + (substN j w).length) =
      blockBaseY omegaSub (sj j t : ℤ) + (lam1 ^ j * wsum pLen w + lam2 ^ j * wsum qLen w) := by
  have h := sj_add j t w hw
  rw [show (sj j t : ℤ) + ((substN j w).length : ℤ) = ((sj j (t + w.length) : ℕ) : ℤ) by rw [h]; push_cast; ring,
    Y_sj, Y_sj]
  have hpre : uPrefix (t + w.length) = uPrefix t ++ w := by
    rw [uPrefix_add]; congr 1
    apply List.ext_getElem (by simp)
    intro l h1 _
    simp only [List.getElem_ofFn]
    rw [hw l (by simpa using h1), List.getD_eq_getElem _ _ (by simpa using h1)]
  rw [hpre, wsum_append]
  congr 1
  have : ellLen j = fun c => lam1 ^ j * pLen c + lam2 ^ j * qLen c := funext (ellLen_eq j)
  rw [this, wsum_add_fun]
  unfold wsum; rw [List.sum_map_mul_left, List.sum_map_mul_left]

/-! ### Smallness of `ε = (λ₂/λ₁)^j` -/

lemma ratio_abs_le : |lam2 / lam1| ≤ 6097 / 10000 := by
  rw [abs_div, abs_of_neg lam2_neg, abs_of_pos lam1_pos, div_le_iff₀ lam1_pos]
  linarith [negl2_b.2, lam1_b.1]

lemma eps_small (j : ℕ) (hj : 20 ≤ j) : |(lam2 / lam1) ^ j| ≤ 1 / 10 ^ 4 := by
  rw [abs_pow]
  calc |lam2 / lam1| ^ j ≤ (6097 / 10000 : ℝ) ^ j := pow_le_pow_left₀ (abs_nonneg _) ratio_abs_le j
    _ ≤ (6097 / 10000 : ℝ) ^ 20 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    _ ≤ 1 / 10 ^ 4 := by norm_num

lemma wsum_pLen_wPlus : (1425 : ℝ) / 10 ≤ wsum pLen wPlus ∧ wsum pLen wPlus ≤ 1426 / 10 := by
  have ha := pLen_false_b; have hb := pLen_true_b
  simp only [wPlus, wsum_cons, wsum_nil]; constructor <;> linarith

lemma wsum_qLen_wPlus : |wsum qLen wPlus| ≤ 100 := by
  have ha := abs_le.mp qLen_false_abs; have hb := abs_le.mp qLen_true_abs
  simp only [wPlus, wsum_cons, wsum_nil]; rw [abs_le]; constructor <;> linarith

lemma wsum_pLen_wMinus : (1289 : ℝ) / 10 ≤ wsum pLen wMinus ∧ wsum pLen wMinus ≤ 1290 / 10 := by
  have ha := pLen_false_b; have hb := pLen_true_b
  simp only [wMinus, wsum_cons, wsum_nil]; constructor <;> linarith

lemma wsum_qLen_wMinus : |wsum qLen wMinus| ≤ 100 := by
  have ha := abs_le.mp qLen_false_abs; have hb := abs_le.mp qLen_true_abs
  simp only [wMinus, wsum_cons, wsum_nil]; rw [abs_le]; constructor <;> linarith

end

end TorquatoStillinger
