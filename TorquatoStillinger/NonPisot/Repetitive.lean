module

public import TorquatoStillinger.NonPisot.Supertile

@[expose] public section


/-!
# The two-sided sequence `omegaSub` is legal and linearly repetitive

`omegaSub` is `u = lim σ^j(a)` on `n ≥ 0` and the reversed limit of `σ^{2k}(b)` on `n < 0`,
i.e. the two-sided `σ²`-fixed point `… σ^{2K}(b) . σ^{2K}(a) …` around the legal seed `b.a`.

* `omegaSub_window_eq`: on `[-|σ^{2K}(b)|, |σ^{2K}(a)|)`, `omegaSub` reads `σ^{2K}(ba)`.
* `omegaSub_legal`: every window of length `n` of `omegaSub` (on either side of `0`)
  is a factor of `σ^{j+2}(a)` whenever `n ≤ |σ^j(b)|`; so `omegaSub` lies in the subshift of `σ`.
* `omegaSub_linearly_repetitive`: every word of length `n ≥ 1` occurring in `omegaSub` occurs in
  every window of length `6250 n`.

Linear repetitivity implies unique ergodicity of the hull (Durand; Lagarias–Pleasants), so the
non-hyperuniform packing `Sigma7Packing omegaSub` is a repetitive, uniquely ergodic structure:
no "random" or aperiodically-disordered ingredient is involved.
-/

namespace TorquatoStillinger

noncomputable section

/-! ### Generic list-window facts -/

/-- A window `l[p, p+n)` as a list. -/
lemma window_infix (l : List Bool) (p n : ℕ) : (l.drop p).take n <:+: l :=
  (List.take_prefix n _).isInfix.trans (List.drop_suffix p l).isInfix

/-- A window contained in a larger window is a factor of it. -/
lemma sub_window (l : List Bool) {p q m L : ℕ} (hpq : p ≤ q) (h : q + m ≤ p + L)
    (hl : q + m ≤ l.length) : (l.drop q).take m <:+: (l.drop p).take L := by
  have e : (l.drop q).take m = (((l.drop p).take L).drop (q - p)).take m := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro i h1 h2
      simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega
  rw [e]; exact window_infix _ _ _

lemma prefix_window (l : List Bool) (n : ℕ) : l.take n = (l.drop 0).take n := by simp

/-! ### Lengths -/

/-- `|σ^j(a)|`. -/
def aLen (j : ℕ) : ℕ := (substN j [false]).length
/-- `|σ^j(b)|`. -/
def bLen (j : ℕ) : ℕ := (substN j [true]).length

lemma substN_two_false : substN 2 [false] = [false, true, true, true, true, false, false, false, false] := by
  decide

lemma bLen_succ (j : ℕ) : bLen (j + 1) = aLen j := by
  unfold bLen aLen; rw [substN_succ_single]; rfl

lemma aLen_succ (j : ℕ) : aLen (j + 1) = aLen j + 4 * bLen j := by
  unfold aLen bLen; rw [substN_succ_single]
  simp only [sigmaSub]
  rw [substN_cons j false [true, true, true, true], substN_cons j true [true, true, true],
    substN_cons j true [true, true], substN_cons j true [true]]
  simp only [List.length_append]; omega

lemma bLen_le_aLen (j : ℕ) : bLen j ≤ aLen j := by
  cases j with
  | zero => simp [bLen, aLen, substN]
  | succ j => rw [bLen_succ, aLen_succ]; omega

lemma aLen_ge (j : ℕ) : j + 1 ≤ aLen j := substN_false_length_ge j

lemma bLen_ge (j : ℕ) : j ≤ bLen j := by
  cases j with
  | zero => simp
  | succ j => rw [bLen_succ]; have := aLen_ge j; omega

lemma bLen_pos (j : ℕ) : 0 < bLen j := substN_length_pos j true

lemma len_single_ge_bLen (j : ℕ) (x : Bool) : bLen j ≤ (substN j [x]).length := by
  cases x
  · exact bLen_le_aLen j
  · exact le_rfl

lemma len_single_le_aLen (j : ℕ) (x : Bool) : (substN j [x]).length ≤ aLen j := by
  cases x
  · exact le_rfl
  · exact bLen_le_aLen j

lemma aLen_succ_le (j : ℕ) : aLen (j + 1) ≤ 5 * aLen j := by
  rw [aLen_succ]; have := bLen_le_aLen j; omega

lemma bLen_mono {i j : ℕ} (h : i ≤ j) : bLen i ≤ bLen j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i k _
    refine ih.trans ?_
    cases k with
    | zero => simp [bLen, substN, subst, sigmaSub]
    | succ k => rw [bLen_succ, bLen_succ, aLen_succ]; omega

/-! ### Factor transfer under `σ^j` -/

lemma substN_infix (j : ℕ) {u v : List Bool} (h : u <:+: v) : substN j u <:+: substN j v := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨substN j s, substN j t, by rw [substN_append, substN_append]⟩

/-- Every two-letter word occurs in `σ²(a) = abbbbaaaa`. -/
lemma pair_infix_sigma2 (x y : Bool) : [x, y] <:+: substN 2 [false] := by
  rw [substN_two_false]
  cases x <;> cases y
  · exact ⟨[false, true, true, true, true, false], [false], rfl⟩
  · exact ⟨[], [true, true, true, false, false, false, false], rfl⟩
  · exact ⟨[false, true, true, true], [false, false, false], rfl⟩
  · exact ⟨[false], [true, true, false, false, false, false], rfl⟩

lemma pair_infix (j : ℕ) (x y : Bool) : substN j [x, y] <:+: substN (j + 2) [false] := by
  rw [substN_add]; exact substN_infix j (pair_infix_sigma2 x y)

/-- `σ^j(a)` is a prefix of every level-`(j+1)` supertile. -/
lemma substN_false_prefix_single (j : ℕ) (x : Bool) : substN j [false] <+: substN (j + 1) [x] := by
  rw [substN_succ_single]
  cases x
  · simp only [sigmaSub]; rw [substN_cons j false [true, true, true, true]]
    exact List.prefix_append _ _
  · exact List.prefix_refl _

/-! ### Windows of supertile concatenations -/

/-- **Inner lemma.** A window of length `n ≤ |σ^j(b)|` of `σ^j(Y)` lies inside `σ^j(xy)` for some
letters `x, y`. -/
lemma window_in_pair (j : ℕ) (Y : List Bool) (p n : ℕ) (hp : p + n ≤ (substN j Y).length)
    (hn : n ≤ bLen j) : ∃ x y : Bool, ((substN j Y).drop p).take n <:+: substN j [x, y] := by
  induction Y generalizing p with
  | nil =>
    rw [substN_nil] at hp ⊢
    refine ⟨false, false, ?_⟩
    have : n = 0 := by simp at hp; omega
    subst this; simp
  | cons x Y ih =>
    rw [substN_cons] at hp ⊢
    set A := substN j [x]
    have hAe : A.length = (substN j [x]).length := rfl
    rcases (Nat.lt_or_ge p A.length).symm with hAp | hAp
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hAp
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show A.length + i - A.length = i by omega]
      exact ih i (by rw [List.length_append] at hp; omega)
    · cases Y with
      | nil =>
        rw [substN_nil, List.append_nil] at hp ⊢
        refine ⟨x, x, ?_⟩
        refine (window_infix A p n).trans ?_
        rw [substN_cons]; exact (List.prefix_append _ _).isInfix
      | cons y Y' =>
        refine ⟨x, y, ?_⟩
        rw [substN_cons, ← List.append_assoc]
        have hB := len_single_ge_bLen j y
        have hAB : (substN j [x, y]) = A ++ substN j [y] := substN_cons j x [y]
        rw [← hAB]
        have hlen : (substN j [x, y]).length = A.length + (substN j [y]).length := by
          rw [hAB, List.length_append]
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        exact window_infix _ _ _

/-- **Outer lemma.** A window of length `L ≥ 2 |σ^j(a)|` of `σ^j(Y)` contains a full level-`j`
supertile `σ^j(x)`. -/
lemma window_contains_tile (j : ℕ) (Y : List Bool) (p L : ℕ) (hp : p + L ≤ (substN j Y).length)
    (hL : 2 * aLen j ≤ L) : ∃ x : Bool, substN j [x] <:+: ((substN j Y).drop p).take L := by
  induction Y generalizing p with
  | nil =>
    rw [substN_nil] at hp
    have := aLen_ge j; simp at hp; omega
  | cons x Y ih =>
    rw [substN_cons] at hp ⊢
    set A := substN j [x]
    have hAe : A.length = (substN j [x]).length := rfl
    rcases (Nat.lt_or_ge p A.length).symm with hAp | hAp
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hAp
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show A.length + i - A.length = i by omega]
      exact ih i (by rw [List.length_append] at hp; omega)
    · cases Y with
      | nil =>
        rw [substN_nil, List.append_nil] at hp
        have := len_single_le_aLen j x; have := aLen_ge j; omega
      | cons y Y' =>
        refine ⟨y, ?_⟩
        set l := A ++ substN j (y :: Y')
        have hl : l = (A ++ substN j [y]) ++ substN j Y' := by
          simp only [l]; rw [substN_cons, List.append_assoc]
        have hA := len_single_le_aLen j x
        have hBl := len_single_le_aLen j y
        have hBpos : 0 < (substN j [y]).length := substN_length_pos j y
        have hll : l.length = A.length + (substN j [y]).length + (substN j Y').length := by
          rw [hl]; simp only [List.length_append]
        have hB : substN j [y] = (l.drop A.length).take (substN j [y]).length := by
          rw [hl, List.append_assoc, List.drop_append_of_le_length le_rfl, List.drop_length,
            List.nil_append, List.take_append_of_le_length le_rfl, List.take_length]
        rw [hB]
        exact sub_window l (le_of_lt hAp) (by omega) (by omega)

/-! ### The two-sided sequence reads `σ^{2K}(ba)` around the origin -/

lemma substN_true_suffix (k : ℕ) : substN (2 * k) [true] <:+ substN (2 * (k + 1)) [true] := by
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, substN_add]
  show substN (2 * k) [true] <:+ substN (2 * k) [false, true, true, true, true]
  rw [show ([false, true, true, true, true] : List Bool) = [false, true, true, true] ++ [true] from rfl,
    substN_append]
  exact List.suffix_append _ _

lemma substN_true_suffix_le {k K : ℕ} (h : k ≤ K) : substN (2 * k) [true] <:+ substN (2 * K) [true] := by
  induction h with
  | refl => exact List.suffix_refl _
  | step _ ih => exact ih.trans (substN_true_suffix _)

lemma vSeq_eq_getD (K n : ℕ) (hn : n < bLen (2 * K)) :
    vSeq n = (substN (2 * K) [true]).reverse.getD n false := by
  unfold vSeq
  have hn' : n < (substN (2 * (n + 1)) [true]).length := by
    have := bLen_ge (2 * (n + 1)); unfold bLen at this; omega
  have key : ∀ {k k' : ℕ}, k ≤ k' → n < (substN (2 * k) [true]).length →
      (substN (2 * k) [true]).reverse.getD n false = (substN (2 * k') [true]).reverse.getD n false := by
    intro k k' hk hnk
    obtain ⟨t, ht⟩ := substN_true_suffix_le hk
    rw [← ht, List.reverse_append, List.getD_append _ _ _ _ (by rw [List.length_reverse]; exact hnk)]
  rcases le_total (n + 1) K with h | h
  · exact key h hn'
  · exact (key h hn).symm

/-- `W_K = σ^{2K}(ba)` and the position of the origin inside it. -/
def WK (K : ℕ) : List Bool := substN (2 * K) [true, false]

lemma WK_eq (K : ℕ) : WK K = substN (2 * K) [true] ++ substN (2 * K) [false] := substN_cons _ _ _

lemma WK_length (K : ℕ) : (WK K).length = bLen (2 * K) + aLen (2 * K) := by
  rw [WK_eq, List.length_append]; rfl

lemma omegaSub_eq_WK (K : ℕ) (z : ℤ) (hz1 : -(bLen (2 * K) : ℤ) ≤ z) (hz2 : z < aLen (2 * K)) :
    omegaSub z = (WK K).getD (z + bLen (2 * K)).toNat false := by
  rw [WK_eq]
  have hb : (substN (2 * K) [true]).length = bLen (2 * K) := rfl
  unfold omegaSub
  split_ifs with h0
  · have hlt : z.toNat < aLen (2 * K) := by omega
    rw [show (z + bLen (2 * K)).toNat = (substN (2 * K) [true]).length + z.toNat by omega,
      List.getD_append_right _ _ _ ((substN (2 * K) [true]).length + z.toNat) (by omega),
      Nat.add_sub_cancel_left]
    exact uSeq_eq_getD _ _ hlt
  · have hlt : (-z - 1).toNat < bLen (2 * K) := by omega
    rw [vSeq_eq_getD K _ hlt, List.getD_reverse _ hlt,
      List.getD_append _ _ _ ((z + bLen (2 * K)).toNat) (by omega)]
    congr 1; omega

/-- The window `ω[z, z+n)` as a list. -/
def owin (z : ℤ) (n : ℕ) : List Bool := List.ofFn (fun i : Fin n => omegaSub (z + i))

lemma owin_length (z : ℤ) (n : ℕ) : (owin z n).length = n := by simp [owin]

lemma owin_eq (K : ℕ) (z : ℤ) (n : ℕ) (hz1 : -(bLen (2 * K) : ℤ) ≤ z)
    (hz2 : z + n ≤ aLen (2 * K)) :
    owin z n = ((WK K).drop (z + bLen (2 * K)).toNat).take n := by
  have hW := WK_length K
  apply List.ext_getElem
  · simp only [owin_length, List.length_take, List.length_drop]; omega
  · intro i h1 h2
    simp only [owin, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    rw [owin_length] at h1
    rw [omegaSub_eq_WK K _ (by omega) (by omega), List.getD_eq_getElem _ _ (by omega)]
    congr 1; omega

/-- Choose `K` so that `W_K` covers `[z, z+n)` and `2K ≥ J`. -/
lemma exists_K (z : ℤ) (n J : ℕ) :
    ∃ K : ℕ, J ≤ 2 * K ∧ -(bLen (2 * K) : ℤ) ≤ z ∧ z + n ≤ aLen (2 * K) := by
  refine ⟨J + z.natAbs + n, by omega, ?_, ?_⟩
  · have := bLen_ge (2 * (J + z.natAbs + n)); omega
  · have := aLen_ge (2 * (J + z.natAbs + n)); omega

lemma WK_substN (K j : ℕ) (h : j ≤ 2 * K) : WK K = substN j (substN (2 * K - j) [true, false]) := by
  unfold WK; rw [← substN_add]; congr 1; omega

/-! ### Main results -/

/-- **Legality.** Every window of `omegaSub` of length `n ≤ |σ^j(b)|` — to the left or to the
right of the origin — is a factor of `σ^{j+2}(a)`. -/
theorem omegaSub_legal (j : ℕ) (z : ℤ) (n : ℕ) (hn : n ≤ bLen j) :
    owin z n <:+: substN (j + 2) [false] := by
  obtain ⟨K, hJ, h1, h2⟩ := exists_K z n j
  rw [owin_eq K z n h1 h2, WK_substN K j hJ]
  have hlen : (z + bLen (2 * K)).toNat + n ≤ (substN j (substN (2 * K - j) [true, false])).length := by
    rw [← WK_substN K j hJ, WK_length]; omega
  obtain ⟨x, y, hxy⟩ := window_in_pair j _ _ n hlen hn
  exact hxy.trans (pair_infix j x y)

/-- **Every window of length `2 |σ^{j+3}(a)|` contains every legal word of length `≤ |σ^j(b)|`.** -/
lemma omegaSub_recurrence (j : ℕ) (k m : ℤ) (n : ℕ) (hn : n ≤ bLen j) :
    owin k n <:+: owin m (2 * aLen (j + 3)) := by
  have hleg := omegaSub_legal j k n hn
  obtain ⟨K, hJ, h1, h2⟩ := exists_K m (2 * aLen (j + 3)) (j + 3)
  rw [owin_eq K m _ h1 h2, WK_substN K (j + 3) hJ]
  have hlen : (m + bLen (2 * K)).toNat + 2 * aLen (j + 3) ≤
      (substN (j + 3) (substN (2 * K - (j + 3)) [true, false])).length := by
    rw [← WK_substN K (j + 3) hJ, WK_length]; omega
  obtain ⟨x, hx⟩ := window_contains_tile (j + 3) _ _ _ hlen le_rfl
  exact hleg.trans ((substN_false_prefix_single (j + 2) x).isInfix.trans hx)

/-- Turn a factor relation of windows into an occurrence position. -/
lemma occ_of_infix {k m : ℤ} {n L : ℕ} (h : owin k n <:+: owin m L) :
    ∃ p : ℤ, m ≤ p ∧ p + n ≤ m + L ∧ ∀ i : ℕ, i < n → omegaSub (p + i) = omegaSub (k + i) := by
  obtain ⟨s, t, hst⟩ := h
  have hlen := congrArg List.length hst
  simp only [List.length_append, owin_length] at hlen
  refine ⟨m + s.length, by omega, by omega, fun i hi => ?_⟩
  have e1 : (owin m L)[s.length + i]'(by rw [owin_length]; omega) = omegaSub (m + s.length + i) := by
    simp only [owin, List.getElem_ofFn]; push_cast; ring_nf
  have e2 : (owin k n)[i]'(by rw [owin_length]; omega) = omegaSub (k + i) := by
    simp only [owin, List.getElem_ofFn]
  rw [← e1, ← e2]
  simp only [← hst]
  rw [List.getElem_append_left (by simp only [List.length_append, owin_length]; omega),
    List.getElem_append_right (by omega)]
  congr 1; omega

/-- **Uniform recurrence (repetitivity) of the two-sided slab sequence.** -/
theorem omegaSub_repetitive (n : ℕ) : ∃ L : ℕ, ∀ k m : ℤ, ∃ p : ℤ, m ≤ p ∧ p + n ≤ m + L ∧
    ∀ i : ℕ, i < n → omegaSub (p + i) = omegaSub (k + i) :=
  ⟨2 * aLen (n + 3), fun k m => occ_of_infix (omegaSub_recurrence n k m n (bLen_ge n))⟩

lemma aLen_add_le (j d : ℕ) : aLen (j + d) ≤ 5 ^ d * aLen j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ]
    have := aLen_succ_le (j + d); nlinarith

/-- **Linear repetitivity**: every legal word of length `n ≥ 1` occurs in every window of
length `6250 n` of `omegaSub`. -/
theorem omegaSub_linearly_repetitive (n : ℕ) (hn : 1 ≤ n) (k m : ℤ) :
    ∃ p : ℤ, m ≤ p ∧ p + n ≤ m + 6250 * n ∧
      ∀ i : ℕ, i < n → omegaSub (p + i) = omegaSub (k + i) := by
  have hex : ∃ j, n ≤ bLen j := ⟨n, bLen_ge n⟩
  classical
  obtain ⟨j, hjn, hmin'⟩ : ∃ j, n ≤ bLen j ∧ ∀ i < j, bLen i < n :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => by have := Nat.find_min hex hi; omega⟩
  have hL : 2 * aLen (j + 3) ≤ 6250 * n := by
    cases j with
    | zero =>
      have : aLen 3 = 29 := by decide
      rw [this]; omega
    | succ i =>
      have hmin : bLen i < n := hmin' i (by omega)
      -- `aLen (i+4) = bLen (i+5) ≤ 5^5 bLen i`, using `aLen (i+4) ≤ 5^4 aLen i`
      -- and `aLen i = bLen (i+1) ≤ 5 bLen i`.
      have h1 := aLen_add_le i 4
      have h2 : aLen i ≤ 5 * bLen i := by
        cases i with
        | zero => simp [aLen, bLen, substN]
        | succ i' => rw [aLen_succ, bLen_succ]; have := bLen_le_aLen i'; omega
      have : aLen (i + 1 + 3) = aLen (i + 4) := rfl
      rw [this]; nlinarith
  obtain ⟨p, h1, h2, h3⟩ := occ_of_infix (omegaSub_recurrence j k m n hjn)
  exact ⟨p, h1, by omega, h3⟩

end

end TorquatoStillinger
