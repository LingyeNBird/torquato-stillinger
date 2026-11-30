module

public import TorquatoStillinger.NonPisot.Constants
public import Mathlib.Data.List.GetD

@[expose] public section


/-!
# The substitution `σ : a ↦ abbbb, b ↦ a` (`a = false` = Block A, `b = true` = Block B)

* `substN j w = σ^j(w)`;
* exact supertile sums: `Σ ψ over σ^j(x) = λ₂^j ψ_x` and
  `Σ heights over σ^j(x) = λ₁^j p_x + λ₂^j q_x`;
* strict-prefix bound: `|Σ ψ over a strict prefix of σ^j(x)| ≤ Kseq j`, `Kseq j = P Σ_{i<j} |λ₂|^i`;
* the one-sided fixed point `uSeq : ℕ → Bool` with `σ^j(uSeq[0,N))` a prefix of `uSeq`.
-/

namespace TorquatoStillinger

noncomputable section

/-- `σ(a) = abbbb`, `σ(b) = a`. -/
def sigmaSub : Bool → List Bool
  | false => [false, true, true, true, true]
  | true => [false]

/-- `σ` on words. -/
def subst (w : List Bool) : List Bool := w.flatMap sigmaSub

/-- `σ^j` on words. -/
def substN : ℕ → List Bool → List Bool
  | 0, w => w
  | j + 1, w => substN j (subst w)

lemma subst_append (u v : List Bool) : subst (u ++ v) = subst u ++ subst v := by
  unfold subst; simp [List.flatMap_append]

lemma subst_nil : subst [] = [] := rfl

lemma substN_nil (j : ℕ) : substN j [] = [] := by
  induction j with
  | zero => rfl
  | succ j ih => simp [substN, subst_nil, ih]

lemma substN_append (j : ℕ) (u v : List Bool) : substN j (u ++ v) = substN j u ++ substN j v := by
  induction j generalizing u v with
  | zero => rfl
  | succ j ih => simp only [substN, subst_append, ih]

lemma substN_cons (j : ℕ) (x : Bool) (w : List Bool) :
    substN j (x :: w) = substN j [x] ++ substN j w := by
  rw [← substN_append]; rfl

lemma substN_add (i j : ℕ) (w : List Bool) : substN (i + j) w = substN i (substN j w) := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, substN, ih]
    -- substN (j+1) w = substN j (subst w); need substN i (substN j (subst w))
    rfl

lemma substN_succ' (j : ℕ) (w : List Bool) : substN (j + 1) w = subst (substN j w) := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    show substN (j + 1) (subst w) = subst (substN j (subst w))
    exact ih (subst w)

lemma substN_succ_single (j : ℕ) (x : Bool) : substN (j + 1) [x] = substN j (sigmaSub x) := by
  show substN j (subst [x]) = _; simp [subst]

/-! ### Weighted sums over words -/

/-- `wsum f w = Σ_{c ∈ w} f c`. -/
def wsum (f : Bool → ℝ) (w : List Bool) : ℝ := (w.map f).sum

@[simp] lemma wsum_nil (f : Bool → ℝ) : wsum f [] = 0 := rfl

lemma wsum_append (f : Bool → ℝ) (u v : List Bool) : wsum f (u ++ v) = wsum f u + wsum f v := by
  unfold wsum; simp

lemma wsum_cons (f : Bool → ℝ) (x : Bool) (w : List Bool) : wsum f (x :: w) = f x + wsum f w := by
  unfold wsum; simp

/-- Linearity: `Σ_f σ^j(w) = Σ_{c ∈ w} Σ_f σ^j(c)`. -/
lemma wsum_substN (f : Bool → ℝ) (j : ℕ) (w : List Bool) :
    wsum f (substN j w) = wsum (fun c => wsum f (substN j [c])) w := by
  induction w with
  | nil => simp [substN_nil]
  | cons x w ih => rw [substN_cons, wsum_append, ih, wsum_cons]

/-- **Exact supertile excess**: `Σ_{c ∈ σ^j(x)} ψ_c = λ₂^j ψ_x`. -/
lemma wsum_psi_substN (j : ℕ) (x : Bool) : wsum psi (substN j [x]) = lam2 ^ j * psi x := by
  induction j generalizing x with
  | zero => simp [substN, wsum]
  | succ j ih =>
    rw [substN_succ_single, wsum_substN]
    cases x
    · simp only [sigmaSub, wsum_cons, wsum_nil, ih]
      rw [pow_succ]
      linear_combination lam2 ^ j * psi_rel
    · simp only [sigmaSub, wsum_cons, wsum_nil, ih]
      rw [pow_succ, psi_false_eq]; ring

/-- Supertile length `ℓ_j(x) = Σ_{c ∈ σ^j(x)} h_c`. -/
def ellLen (j : ℕ) (x : Bool) : ℝ := wsum blockHeight (substN j [x])

lemma wsum_pLen_sigma (x : Bool) : wsum pLen (sigmaSub x) = lam1 * pLen x := by
  cases x <;> simp only [sigmaSub, wsum_cons, wsum_nil, pLen] <;> simp
  · linear_combination (-coefA) * lam1_sq
  · ring

lemma wsum_qLen_sigma (x : Bool) : wsum qLen (sigmaSub x) = lam2 * qLen x := by
  cases x <;> simp only [sigmaSub, wsum_cons, wsum_nil, qLen] <;> simp
  · linear_combination (-coefB) * lam2_sq
  · ring

lemma wsum_pLen_substN (j : ℕ) (x : Bool) : wsum pLen (substN j [x]) = lam1 ^ j * pLen x := by
  induction j generalizing x with
  | zero => simp [substN, wsum]
  | succ j ih =>
    rw [substN_succ_single, wsum_substN]
    have h : wsum (fun c => wsum pLen (substN j [c])) (sigmaSub x) =
        lam1 ^ j * wsum pLen (sigmaSub x) := by
      simp only [ih]; unfold wsum; rw [List.sum_map_mul_left]
    rw [h, wsum_pLen_sigma, pow_succ]; ring

lemma wsum_qLen_substN (j : ℕ) (x : Bool) : wsum qLen (substN j [x]) = lam2 ^ j * qLen x := by
  induction j generalizing x with
  | zero => simp [substN, wsum]
  | succ j ih =>
    rw [substN_succ_single, wsum_substN]
    have h : wsum (fun c => wsum qLen (substN j [c])) (sigmaSub x) =
        lam2 ^ j * wsum qLen (sigmaSub x) := by
      simp only [ih]; unfold wsum; rw [List.sum_map_mul_left]
    rw [h, wsum_qLen_sigma, pow_succ]; ring

lemma wsum_add_fun (f g : Bool → ℝ) (w : List Bool) :
    wsum (fun c => f c + g c) w = wsum f w + wsum g w := by
  unfold wsum; simp [List.sum_map_add]

/-- **Exact supertile length**: `ℓ_j(x) = λ₁^j p_x + λ₂^j q_x`. -/
lemma ellLen_eq (j : ℕ) (x : Bool) : ellLen j x = lam1 ^ j * pLen x + lam2 ^ j * qLen x := by
  unfold ellLen
  have : blockHeight = fun c => pLen c + qLen c := funext blockHeight_decomp
  rw [this, wsum_add_fun, wsum_pLen_substN, wsum_qLen_substN]

/-! ### Strict-prefix bound -/

/-- `P = |ψ_a| = -ψ_a`. -/
def Pconst : ℝ := -psi false

/-- `Kseq j = P Σ_{i<j} |λ₂|^i`. -/
def Kseq (j : ℕ) : ℝ := Pconst * ∑ i ∈ Finset.range j, (-lam2) ^ i

lemma psi_true_bounds : (224141 : ℝ) / 10 ^ 6 < psi true ∧ psi true < 224142 / 10 ^ 6 := by
  rw [psi_true_eq]
  have hd := den_pos
  have hs2 := s2_tight
  have hl := s17_tight
  have hden : den = (4 + 2 * s2) - (1 - s17) / 2 * (7 + 2 * s2) := rfl
  constructor
  · rw [lt_div_iff₀ hd, hden]; nlinarith
  · rw [div_lt_iff₀ hd, hden]; nlinarith

lemma lam2_bounds : (-156155282 : ℝ) / 10 ^ 8 < lam2 ∧ lam2 < -156155281 / 10 ^ 8 := by
  unfold lam2; constructor <;> linarith [s17_tight.1, s17_tight.2]

lemma psi_false_bounds : (-35001 : ℝ) / 10 ^ 5 < psi false ∧ psi false < -34999 / 10 ^ 5 := by
  rw [psi_false_eq]
  have h1 := psi_true_bounds; have h2 := lam2_bounds
  constructor <;> nlinarith

lemma Pconst_pos : 0 < Pconst := by unfold Pconst; linarith [psi_false_bounds.2]

/-- Strict prefix sums of `σ(x)` are bounded by `P`. -/
lemma sigma_prefix_bound (x : Bool) (i : ℕ) (hi : i < (sigmaSub x).length) :
    |wsum psi ((sigmaSub x).take i)| ≤ Pconst := by
  have h1 := psi_true_bounds; have h2 := psi_false_bounds
  have hP : Pconst = -psi false := rfl
  cases x
  · simp only [sigmaSub, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [sigmaSub, List.take, wsum_cons, wsum_nil, add_zero] <;>
      rw [abs_le] <;> constructor <;> linarith
  · simp only [sigmaSub, List.length_cons, List.length_nil] at hi
    interval_cases i
    simp only [List.take, wsum_nil, abs_zero]; linarith

/-- Decomposition of a strict prefix of `σ^j(w)` into full supertiles plus a strict prefix
of one supertile. -/
lemma take_substN_decomp (j : ℕ) (w : List Bool) (l : ℕ) (hl : l < (substN j w).length) :
    ∃ i : ℕ, ∃ l' : ℕ, i < w.length ∧ l' < (substN j [w.getD i false]).length ∧
      wsum psi ((substN j w).take l) =
        lam2 ^ j * wsum psi (w.take i) + wsum psi ((substN j [w.getD i false]).take l') := by
  induction w generalizing l with
  | nil => simp [substN_nil] at hl
  | cons x w ih =>
    rw [substN_cons] at hl ⊢
    by_cases hlt : l < (substN j [x]).length
    · refine ⟨0, l, by simp, by simpa using hlt, ?_⟩
      rw [List.take_append_of_le_length (le_of_lt hlt)]
      simp
    · push Not at hlt
      have hl2 : l - (substN j [x]).length < (substN j w).length := by
        rw [List.length_append] at hl; omega
      obtain ⟨i, l', hi, hl', heq⟩ := ih (l - (substN j [x]).length) hl2
      refine ⟨i + 1, l', by simp; omega, by simpa using hl', ?_⟩
      rw [List.take_append, List.take_of_length_le hlt, wsum_append, heq]
      have hx := wsum_psi_substN j x
      simp only [List.take_succ_cons, wsum_cons, List.getD_cons_succ]
      rw [hx]; ring

/-- **Strict-prefix bound**: every strict prefix of `σ^j(x)` has `|Σ ψ| ≤ Kseq j`. -/
lemma strict_prefix_bound (j : ℕ) (x : Bool) (l : ℕ) (hl : l < (substN j [x]).length) :
    |wsum psi ((substN j [x]).take l)| ≤ Kseq j := by
  induction j generalizing x l with
  | zero =>
    simp only [substN, List.length_singleton] at hl
    have : l = 0 := by omega
    subst this; simp [Kseq]
  | succ j ih =>
    rw [substN_succ_single] at hl ⊢
    obtain ⟨i, l', hi, hl', heq⟩ := take_substN_decomp j (sigmaSub x) l hl
    rw [heq]
    have h1 : |lam2 ^ j * wsum psi ((sigmaSub x).take i)| ≤ (-lam2) ^ j * Pconst := by
      rw [abs_mul, abs_pow, abs_of_neg lam2_neg]
      exact mul_le_mul_of_nonneg_left (sigma_prefix_bound x i hi) (pow_nonneg (by linarith [lam2_neg]) _)
    have h2 := ih (sigmaSub x |>.getD i false) l' hl'
    have hK : Kseq (j + 1) = (-lam2) ^ j * Pconst + Kseq j := by
      unfold Kseq; rw [Finset.sum_range_succ]; ring
    rw [hK]
    calc |lam2 ^ j * wsum psi ((sigmaSub x).take i) + wsum psi ((substN j [(sigmaSub x).getD i false]).take l')|
        ≤ |lam2 ^ j * wsum psi ((sigmaSub x).take i)| + |wsum psi ((substN j [(sigmaSub x).getD i false]).take l')| :=
          abs_add_le _ _
      _ ≤ (-lam2) ^ j * Pconst + Kseq j := add_le_add h1 h2

/-- `Kseq j ≤ |λ₂|^j · P / (|λ₂| - 1)`. -/
lemma Kseq_le (j : ℕ) : Kseq j ≤ (-lam2) ^ j * (Pconst / (-lam2 - 1)) := by
  have hr : 1 < -lam2 := by linarith [lam2_lt_neg_one]
  unfold Kseq
  rw [geom_sum_eq (ne_of_gt hr)]
  have hP := Pconst_pos
  have hd : 0 < -lam2 - 1 := by linarith
  rw [mul_div_assoc', div_le_iff₀ hd, mul_div_assoc', div_mul_cancel₀ _ (ne_of_gt hd)]
  have : 0 ≤ (-lam2) ^ j := pow_nonneg (by linarith) _
  nlinarith

/-! ### The one-sided fixed point `uSeq` -/

lemma substN_length_pos (j : ℕ) (x : Bool) : 0 < (substN j [x]).length := by
  induction j generalizing x with
  | zero => simp [substN]
  | succ j ih =>
    rw [substN_succ_single]
    cases x
    · simp only [sigmaSub]; rw [substN_cons, List.length_append]; have := ih false; omega
    · simp only [sigmaSub]; exact ih false

lemma substN_false_prefix (j : ℕ) : substN j [false] <+: substN (j + 1) [false] := by
  rw [substN_add j 1]  -- substN (j+1) = substN j (substN 1 ..)
  show substN j [false] <+: substN j (subst [false])
  have : subst [false] = [false] ++ [true, true, true, true] := rfl
  rw [this, substN_append]
  exact List.prefix_append _ _

lemma substN_false_length_ge (j : ℕ) : j + 1 ≤ (substN j [false]).length := by
  induction j with
  | zero => simp [substN]
  | succ j ih =>
    have h1 : substN (j + 1) [false] = substN j [false] ++ substN j [true, true, true, true] := by
      rw [substN_add j 1]
      show substN j (subst [false]) = _
      rw [show subst [false] = [false] ++ [true, true, true, true] from rfl, substN_append]
    rw [h1, List.length_append]
    have : 0 < (substN j [true, true, true, true]).length := by
      rw [substN_cons, List.length_append]; have := substN_length_pos j true; omega
    omega

lemma substN_false_prefix_le {j k : ℕ} (h : j ≤ k) : substN j [false] <+: substN k [false] := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (substN_false_prefix _)

/-- The fixed point `u = lim σ^j(a)`. -/
def uSeq (n : ℕ) : Bool := (substN (n + 1) [false]).getD n false

lemma uSeq_eq_getD (k n : ℕ) (hn : n < (substN k [false]).length) :
    uSeq n = (substN k [false]).getD n false := by
  unfold uSeq
  have hn' : n < (substN (n + 1) [false]).length :=
    lt_of_lt_of_le (Nat.lt_succ_self n) (substN_false_length_ge (n + 1) |>.trans' (by omega))
  rcases le_total (n + 1) k with h | h
  · obtain ⟨t, ht⟩ := substN_false_prefix_le h
    rw [← ht, List.getD_append _ _ _ _ hn']
  · obtain ⟨t, ht⟩ := substN_false_prefix_le h
    rw [← ht, List.getD_append _ _ _ _ hn]

/-- The first `N` letters of `u`. -/
def uPrefix (N : ℕ) : List Bool := List.ofFn (fun i : Fin N => uSeq i)

lemma uPrefix_length (N : ℕ) : (uPrefix N).length = N := by simp [uPrefix]

lemma uPrefix_succ (N : ℕ) : uPrefix (N + 1) = uPrefix N ++ [uSeq N] := by
  unfold uPrefix; rw [List.ofFn_succ_last]; rfl

lemma uPrefix_add (N k : ℕ) :
    uPrefix (N + k) = uPrefix N ++ List.ofFn (fun i : Fin k => uSeq (N + i)) := by
  induction k with
  | zero => simp [uPrefix]
  | succ k ih =>
    rw [← Nat.add_assoc, uPrefix_succ, ih, List.ofFn_succ_last, List.append_assoc]
    rfl

/-- `uPrefix N` is a prefix of `σ^k(a)` whenever `N ≤ |σ^k(a)|`. -/
lemma uPrefix_eq_take (k N : ℕ) (hN : N ≤ (substN k [false]).length) :
    uPrefix N = (substN k [false]).take N := by
  apply List.ext_getElem
  · simp [uPrefix_length, List.length_take, hN]
  · intro i h1 h2
    simp only [uPrefix, List.getElem_ofFn, List.getElem_take]
    have hi : i < (substN k [false]).length := by rw [uPrefix_length] at h1; omega
    rw [uSeq_eq_getD k i hi, List.getD_eq_getElem _ _ hi]

/-- **Fixed-point property**: for every `j, N`, the word `σ^j(u[0,N))` is a prefix of `u`:
`uSeq i = (σ^j(u[0,N))).getD i` for `i < |σ^j(u[0,N))|`. -/
lemma uSeq_substN_prefix (j N i : ℕ) (hi : i < (substN j (uPrefix N)).length) :
    uSeq i = (substN j (uPrefix N)).getD i false := by
  -- choose `k` with `N ≤ |σ^k(a)|`
  have hk : N ≤ (substN N [false]).length := le_trans (Nat.le_succ N) (substN_false_length_ge N)
  rw [uPrefix_eq_take N N hk] at hi ⊢
  obtain ⟨t, ht⟩ := List.take_prefix N (substN N [false])
  have hpre : substN j ((substN N [false]).take N) <+: substN (j + N) [false] := by
    rw [substN_add]
    conv_rhs => rw [← List.take_append_drop N (substN N [false])]
    rw [substN_append]; exact List.prefix_append _ _
  obtain ⟨s, hs⟩ := hpre
  have hi' : i < (substN (j + N) [false]).length := by rw [← hs, List.length_append]; omega
  rw [uSeq_eq_getD (j + N) i hi', ← hs, List.getD_append _ _ _ _ hi]

end

end TorquatoStillinger
