module

public import TorquatoStillinger.Stress
public import Mathlib.Data.Finset.Interval

@[expose] public section


/-!
# Strict Jamming of `Sigma7Packing ω` for Every Slab Sequence `ω : ℤ → Bool`

This module proves that for **every** binary slab sequence `ω : ℤ → Bool`, the infinite
unit-diameter disk packing `Sigma7Packing ω` is **strictly jammed**:
1. **Locally jammed (`sigma7_locallyJammed`)**: zero rattlers — proved directly from the
   strictly positive equilibrium self-stress and linear independence of adjacent bulk bonds.
2. **Collectively jammed (`sigma7_collectivelyJammed`)**: no finite subset of disks can
   undergo a nontrivial infinitesimal collective motion — proved via the finite-region
   work-boundary identity and exact bar rigidity (`sigma7_barRigid`) of the triangulated
   twin-slab contact network.
3. **Globally strictly jammed (`sigma7_globallyStrictlyJammed`)**: for any non-volume-increasing
   macroscopic linear strain `A` (`tr(A) ≤ 0`) and any uniformly bounded microscopic
   displacement field `u`, if `v(p) = A p + u(p)` is an infinitesimal flex, then `A` is
   skew-symmetric (`A + Aᵀ = 0`). Proved without integrals by combining the exact isotropic
   block stress tensor (`block_stress_isotropic`), the finite-box work-boundary identity,
   and quantitative triangle/grain-boundary rigidity with discrete telescoping sums.
4. **$C^1$ smooth-curve corollary (`sigma7_strictlyJammed_of_curve`)**: any $C^1$ hard-sphere
   deformation curve `γ(t, p)` with `γ'(0, p) = A p + u(p)` (`tr(A) ≤ 0`, `u` bounded) has
   skew-symmetric `A`.
-/

namespace TorquatoStillinger

/-! ### Section 1: Local Jamming (Zero Rattlers) -/

/-- If every element of a list maps to a non-positive real and the sum is `0`, then every
element maps to `0`. -/
private lemma list_map_eq_zero_of_sum_eq_zero_of_nonpos {α : Type*} (l : List α) (f : α → ℝ)
    (hnonpos : ∀ x ∈ l, f x ≤ 0) (hsum : (l.map f).sum = 0) :
    ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have ha : f a ≤ 0 := hnonpos a (List.mem_cons_self ..)
    have ht_nonpos : ∀ x ∈ t, f x ≤ 0 := fun x hx => hnonpos x (List.mem_cons_of_mem a hx)
    have ht_sum_le : (t.map f).sum ≤ 0 := by
      clear hsum ha ih hnonpos
      induction t with
      | nil => simp
      | cons b s ihs =>
        simp only [List.map_cons, List.sum_cons]
        have hb := ht_nonpos b (List.mem_cons_self ..)
        have hs := ihs (fun x hx => ht_nonpos x (List.mem_cons_of_mem b hx))
        linarith
    have ha0 : f a = 0 := by linarith
    have ht0 : (t.map f).sum = 0 := by linarith
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha0
    · exact ih ht_nonpos ht0 x hxt

private lemma site_eq {ω : ℤ → Bool} {n1 n2 : ℤ} {d1 d2 : Bool} {k1 k2 : ℕ}
    {h1 : k1 < blockH (ω n1)} {h2 : k2 < blockH (ω n2)} {m1 m2 : ℤ}
    (hn : n1 = n2) (hd : d1 = d2) (hk : k1 = k2) (hm : m1 = m2) :
    (⟨n1, d1, k1, h1, m1⟩ : Site ω) = ⟨n2, d2, k2, h2, m2⟩ := by
  subst hn; subst hd; subst hk; subst hm; rfl

private lemma Ico_int_add_one (a b : ℤ) (hab : a ≤ b) :
    Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_insert]
  omega

private lemma list_map_eq_zero_of_all_zero {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, h a (List.mem_cons_self ..), zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma list_map_neg_sum {α : Type*} (l : List α) (f : α → ℝ) :
    -(l.map f).sum = (l.map (fun x => -f x)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, neg_add, ih]

private lemma zero_of_dot_b1U_b2U {w : Vec2} (h1 : dot b1U w = 0) (h2 : dot b2U w = 0) :
    w = (0, 0) := by
  simp only [dot, b1U, b2U] at h1 h2
  have hs7 := s7_ne_zero
  have hs3 := s3_ne_zero
  have e1 : -5 * w.1 + s3 * w.2 = 0 := by
    have : (-5 * w.1 + s3 * w.2) / (2 * s7) = 0 := by
      calc (-5 * w.1 + s3 * w.2) / (2 * s7) = -5 / (2 * s7) * w.1 + s3 / (2 * s7) * w.2 := by ring
        _ = 0 := h1
    exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
  have e2 : 4 * w.1 + 2 * s3 * w.2 = 0 := by
    have : (4 * w.1 + 2 * s3 * w.2) / (2 * s7) = 0 := by
      calc (4 * w.1 + 2 * s3 * w.2) / (2 * s7) = 4 / (2 * s7) * w.1 + 2 * s3 / (2 * s7) * w.2 := by ring
        _ = 0 := h2
    exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
  have hw1 : w.1 = 0 := by linarith
  have hw2 : w.2 = 0 := by
    have : s3 * w.2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hs3
  exact Prod.ext hw1 hw2

private lemma zero_of_dot_b1D_b2D {w : Vec2} (h1 : dot b1D w = 0) (h2 : dot b2D w = 0) :
    w = (0, 0) := by
  simp only [dot, b1D, b2D] at h1 h2
  have hs7 := s7_ne_zero
  have hs3 := s3_ne_zero
  have e1 : 5 * w.1 + s3 * w.2 = 0 := by
    have : (5 * w.1 + s3 * w.2) / (2 * s7) = 0 := by
      calc (5 * w.1 + s3 * w.2) / (2 * s7) = 5 / (2 * s7) * w.1 + s3 / (2 * s7) * w.2 := by ring
        _ = 0 := h1
    exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
  have e2 : -4 * w.1 + 2 * s3 * w.2 = 0 := by
    have : (-4 * w.1 + 2 * s3 * w.2) / (2 * s7) = 0 := by
      calc (-4 * w.1 + 2 * s3 * w.2) / (2 * s7) = -4 / (2 * s7) * w.1 + 2 * s3 / (2 * s7) * w.2 := by ring
        _ = 0 := h2
    exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
  have hw1 : w.1 = 0 := by linarith
  have hw2 : w.2 = 0 := by
    have : s3 * w.2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hs3
  exact Prod.ext hw1 hw2

/-- Every sphere in `Sigma7Packing ω` is locally jammed (no rattlers). -/
theorem sigma7_locallyJammed (ω : ℤ → Bool) : IsLocallyJammed (Sigma7Packing ω) := by
  rintro p ⟨i, rfl⟩ w hw
  have hsum := equilibrium_dot ω i w
  have hnonpos : ∀ q ∈ incidentContacts ω i,
      q.2 * dot (vsub (sitePos ω q.1) (sitePos ω i)) w ≤ 0 := by
    rintro ⟨j, wt⟩ hj
    have hmem : IsContact (Sigma7Packing ω) (sitePos ω i) (sitePos ω j) ∧ (1 : ℝ) / 2 ≤ wt := by
      rcases List.mem_append.mp hj with hup | hdn
      · have h := mem_upContacts_isContact hup
        exact ⟨h.1, h.2.1⟩
      · have h := mem_downContacts_isContact hdn
        exact ⟨h.1, h.2.1⟩
    have hge := hw (sitePos ω j) hmem.1
    have hneg : dot (vsub (sitePos ω j) (sitePos ω i)) w =
        -dot (vsub (sitePos ω i) (sitePos ω j)) w := by
      unfold dot vsub; ring
    rw [hneg]
    nlinarith [hmem.2]
  have hall0 := list_map_eq_zero_of_sum_eq_zero_of_nonpos _ _ hnonpos hsum
  have hdot0 : ∀ j wt, (j, wt) ∈ incidentContacts ω i →
      dot (vsub (sitePos ω j) (sitePos ω i)) w = 0 := by
    intro j wt hj
    have h0 := hall0 (j, wt) hj
    have hwt : (1 : ℝ) / 2 ≤ wt := by
      rcases List.mem_append.mp hj with hup | hdn
      · exact (mem_upContacts_isContact hup).2.1
      · exact (mem_downContacts_isContact hdn).2.1
    exact (mul_eq_zero.mp h0).resolve_left (by linarith)
  rcases i with ⟨n, isD, k, hk, m⟩
  have hH : 6 ≤ blockH (ω n) := blockH_ge_six (ω n)
  by_cases hlow : k + 2 < blockH (ω n)
  · have h1 : k + 1 < blockH (ω n) := by omega
    cases isD
    · have hm1 : (⟨n, false, k + 1, h1, m⟩, wInt (ω n) k 1) ∈ incidentContacts ω ⟨n, false, k, hk, m⟩ := by
        apply List.mem_append_left
        unfold upContacts; simp [h1]
      have hm2 : (⟨n, false, k + 2, hlow, m + 1⟩, wInt (ω n) k 2) ∈ incidentContacts ω ⟨n, false, k, hk, m⟩ := by
        apply List.mem_append_left
        unfold upContacts; simp [hlow]
      have hd1 := hdot0 _ _ hm1; rw [sitePos_U_b1] at hd1
      have hd2 := hdot0 _ _ hm2; rw [sitePos_U_b2] at hd2
      exact zero_of_dot_b1U_b2U hd1 hd2
    · have hm1 : (⟨n, true, k + 1, h1, m⟩, wInt (ω n) k 1) ∈ incidentContacts ω ⟨n, true, k, hk, m⟩ := by
        apply List.mem_append_left
        unfold upContacts; simp [h1]
      have hm2 : (⟨n, true, k + 2, hlow, m - 1⟩, wInt (ω n) k 2) ∈ incidentContacts ω ⟨n, true, k, hk, m⟩ := by
        apply List.mem_append_left
        unfold upContacts; simp [hlow]
      have hd1 := hdot0 _ _ hm1; rw [sitePos_D_b1] at hd1
      have hd2 := hdot0 _ _ hm2; rw [sitePos_D_b2] at hd2
      exact zero_of_dot_b1D_b2D hd1 hd2
  · have hk2 : 2 ≤ k := by omega
    have hk1 : 1 ≤ k := by omega
    cases isD
    · have hm1 : (⟨n, false, k - 1, by omega, m⟩, wInt (ω n) (k - 1) 1) ∈
          incidentContacts ω ⟨n, false, k, hk, m⟩ := by
        apply List.mem_append_right
        unfold downContacts; simp [hk1]
      have hm2 : (⟨n, false, k - 2, by omega, m - 1⟩, wInt (ω n) (k - 2) 2) ∈
          incidentContacts ω ⟨n, false, k, hk, m⟩ := by
        apply List.mem_append_right
        unfold downContacts; simp [hk2]
      have hd1 := hdot0 _ _ hm1
      have hd2 := hdot0 _ _ hm2
      have hpos1 : vsub (sitePos ω ⟨n, false, k, hk, m⟩)
          (sitePos ω ⟨n, false, k - 1, by omega, m⟩) = b1U := by
        have hk' : (k - 1) + 1 = k := by omega
        have := sitePos_U_b1 ω n (k - 1) (by omega) m
        convert this using 2; ext <;> simp [hk']
      have hpos2 : vsub (sitePos ω ⟨n, false, k, hk, m⟩)
          (sitePos ω ⟨n, false, k - 2, by omega, m - 1⟩) = b2U := by
        have hk' : (k - 2) + 2 = k := by omega
        have hm' : (m - 1) + 1 = m := by omega
        have := sitePos_U_b2 ω n (k - 2) (by omega) (m - 1)
        convert this using 2; ext <;> simp [hk', hm']
      have h1' : dot b1U w = 0 := by
        rw [← hpos1]
        have : dot (vsub (sitePos ω ⟨n, false, k, hk, m⟩) (sitePos ω ⟨n, false, k - 1, by omega, m⟩)) w =
            -dot (vsub (sitePos ω ⟨n, false, k - 1, by omega, m⟩) (sitePos ω ⟨n, false, k, hk, m⟩)) w := by
          unfold dot vsub; ring
        linarith
      have h2' : dot b2U w = 0 := by
        rw [← hpos2]
        have : dot (vsub (sitePos ω ⟨n, false, k, hk, m⟩) (sitePos ω ⟨n, false, k - 2, by omega, m - 1⟩)) w =
            -dot (vsub (sitePos ω ⟨n, false, k - 2, by omega, m - 1⟩) (sitePos ω ⟨n, false, k, hk, m⟩)) w := by
          unfold dot vsub; ring
        linarith
      exact zero_of_dot_b1U_b2U h1' h2'
    · have hm1 : (⟨n, true, k - 1, by omega, m⟩, wInt (ω n) (k - 1) 1) ∈
          incidentContacts ω ⟨n, true, k, hk, m⟩ := by
        apply List.mem_append_right
        unfold downContacts; simp [hk1]
      have hm2 : (⟨n, true, k - 2, by omega, m + 1⟩, wInt (ω n) (k - 2) 2) ∈
          incidentContacts ω ⟨n, true, k, hk, m⟩ := by
        apply List.mem_append_right
        unfold downContacts; simp [hk2]
      have hd1 := hdot0 _ _ hm1
      have hd2 := hdot0 _ _ hm2
      have hpos1 : vsub (sitePos ω ⟨n, true, k, hk, m⟩)
          (sitePos ω ⟨n, true, k - 1, by omega, m⟩) = b1D := by
        have hk' : (k - 1) + 1 = k := by omega
        have := sitePos_D_b1 ω n (k - 1) (by omega) m
        convert this using 2; ext <;> simp [hk']
      have hpos2 : vsub (sitePos ω ⟨n, true, k, hk, m⟩)
          (sitePos ω ⟨n, true, k - 2, by omega, m + 1⟩) = b2D := by
        have hk' : (k - 2) + 2 = k := by omega
        have hm' : (m + 1) - 1 = m := by omega
        have := sitePos_D_b2 ω n (k - 2) (by omega) (m + 1)
        convert this using 2; ext <;> simp [hk', hm']
      have h1' : dot b1D w = 0 := by
        rw [← hpos1]
        have : dot (vsub (sitePos ω ⟨n, true, k, hk, m⟩) (sitePos ω ⟨n, true, k - 1, by omega, m⟩)) w =
            -dot (vsub (sitePos ω ⟨n, true, k - 1, by omega, m⟩) (sitePos ω ⟨n, true, k, hk, m⟩)) w := by
          unfold dot vsub; ring
        linarith
      have h2' : dot b2D w = 0 := by
        rw [← hpos2]
        have : dot (vsub (sitePos ω ⟨n, true, k, hk, m⟩) (sitePos ω ⟨n, true, k - 2, by omega, m + 1⟩)) w =
            -dot (vsub (sitePos ω ⟨n, true, k - 2, by omega, m + 1⟩) (sitePos ω ⟨n, true, k, hk, m⟩)) w := by
          unfold dot vsub; ring
        linarith
      exact zero_of_dot_b1D_b2D h1' h2'

/-! ### Section 2: Finite-Region Work-Boundary Identity -/

/-- Target sites in `upContacts ω i` are pairwise distinct. -/
lemma upContacts_fst_nodup (ω : ℤ → Bool) (i : Site ω) :
    ((upContacts ω i).map Prod.fst).Nodup := by
  rcases i with ⟨n, isD, k, hk, m⟩
  unfold upContacts; dsimp only
  cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_append] <;>
    (repeat' split_ifs) <;> simp <;> (try omega)

/-- Source sites in `downContacts ω i` are pairwise distinct. -/
lemma downContacts_fst_nodup (ω : ℤ → Bool) (i : Site ω) :
    ((downContacts ω i).map Prod.fst).Nodup := by
  rcases i with ⟨n, isD, k, hk, m⟩
  unfold downContacts; dsimp only
  cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_append] <;>
    (repeat' split_ifs) <;> simp <;> (try omega)

/-- Lookup the unique weight associated to key `a` in a key-distinct association list. -/
private def lookupWeight {α : Type*} [DecidableEq α] (l : List (α × ℝ)) (a : α) : ℝ :=
  ((l.filter (fun p => decide (p.1 = a))).map Prod.snd).sum

private lemma lookupWeight_eq_of_mem {α : Type*} [DecidableEq α] {l : List (α × ℝ)}
    (hn : (l.map Prod.fst).Nodup) {a : α} {w : ℝ} (hm : (a, w) ∈ l) :
    lookupWeight l a = w := by
  induction l with
  | nil => simp at hm
  | cons p t ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases hn with ⟨hnotmem, ht⟩
    unfold lookupWeight
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hm with rfl | hmt
    · simp only [decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have hfilt : t.filter (fun q => decide (q.1 = a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        simp only [decide_eq_true_eq]
        intro heq
        exact hnotmem (List.mem_map.mpr ⟨q, hq, heq⟩)
      rw [hfilt]; simp
    · have hne : p.1 ≠ a := by
        intro heq
        exact hnotmem (heq ▸ List.mem_map_of_mem (f := Prod.fst) hmt)
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih ht hmt

private lemma lookupWeight_eq_zero_of_not_mem {α : Type*} [DecidableEq α] {l : List (α × ℝ)}
    {a : α} (hm : ∀ w, (a, w) ∉ l) : lookupWeight l a = 0 := by
  unfold lookupWeight
  have hfilt : l.filter (fun q => decide (q.1 = a)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro q hq
    simp only [decide_eq_true_eq]
    intro heq
    exact hm q.2 (by rwa [← heq])
  rw [hfilt]; simp

private lemma list_sum_in_finset_eq_finset_sum {α : Type*} [DecidableEq α]
    (l : List (α × ℝ)) (hn : (l.map Prod.fst).Nodup) (S : Finset α)
    (g : α → ℝ → ℝ) (hg0 : ∀ a, g a 0 = 0) :
    (l.map (fun p => if p.1 ∈ S then g p.1 p.2 else 0)).sum =
    ∑ j ∈ S, g j (lookupWeight l j) := by
  induction l with
  | nil =>
    simp [lookupWeight, hg0]
  | cons p t ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases hn with ⟨hnotmem, ht⟩
    simp only [List.map_cons, List.sum_cons, ih ht]
    have hlookup : ∀ j : α, lookupWeight (p :: t) j =
        if p.1 = j then p.2 else lookupWeight t j := by
      intro j
      by_cases h : p.1 = j
      · subst h
        simp only [↓reduceIte]
        exact lookupWeight_eq_of_mem (by simp [hnotmem, ht]) (List.mem_cons_self ..)
      · simp only [h, ↓reduceIte]
        unfold lookupWeight
        simp [h]
    have hlookup_t_p : lookupWeight t p.1 = 0 :=
      lookupWeight_eq_zero_of_not_mem (fun w hw => hnotmem (List.mem_map.mpr ⟨(p.1, w), hw, rfl⟩))
    by_cases hpS : p.1 ∈ S
    · simp only [hpS, ↓reduceIte]
      have h1 : ∑ j ∈ S, g j (lookupWeight (p :: t) j) =
          g p.1 (lookupWeight (p :: t) p.1) + ∑ j ∈ S.erase p.1, g j (lookupWeight (p :: t) j) := by
        rw [← Finset.add_sum_erase S _ hpS]
      have h2 : ∑ j ∈ S, g j (lookupWeight t j) =
          g p.1 (lookupWeight t p.1) + ∑ j ∈ S.erase p.1, g j (lookupWeight t j) := by
        rw [← Finset.add_sum_erase S _ hpS]
      rw [h1, h2, hlookup p.1, if_pos rfl, hlookup_t_p, hg0 p.1, zero_add]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hne : p.1 ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [hlookup j, if_neg hne]
    · simp only [hpS, ↓reduceIte, zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      have hne : p.1 ≠ j := fun h => hpS (h ▸ hj)
      rw [hlookup j, if_neg hne]

private lemma lookupWeight_up_eq_down (ω : ℤ → Bool) (i j : Site ω) :
    lookupWeight (upContacts ω i) j = lookupWeight (downContacts ω j) i := by
  by_cases h : ∃ w, (j, w) ∈ upContacts ω i
  · rcases h with ⟨w, hw⟩
    have hdn : (i, w) ∈ downContacts ω j := (mem_upContacts_iff_mem_downContacts ω i j w).mp hw
    rw [lookupWeight_eq_of_mem (upContacts_fst_nodup ω i) hw,
        lookupWeight_eq_of_mem (downContacts_fst_nodup ω j) hdn]
  · push Not at h
    have hdn : ∀ w, (i, w) ∉ downContacts ω j :=
      fun w hw => h w ((mem_upContacts_iff_mem_downContacts ω i j w).mpr hw)
    rw [lookupWeight_eq_zero_of_not_mem h, lookupWeight_eq_zero_of_not_mem hdn]

private lemma list_map_split_ite {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) :
    (l.map f).sum =
    (l.map (fun x => if P x then f x else 0)).sum +
    (l.map (fun x => if P x then 0 else f x)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    split_ifs <;> ring

/-- **Exact finite-region work-boundary identity**: for any finite set of sites `S` and any
displacement field `f : Site ω → Vec2`, the weighted internal edge stretch sum over `S` equals
the boundary virtual work exerted by contacts exiting `S`. -/
theorem finset_work_boundary (ω : ℤ → Bool) (S : Finset (Site ω)) (f : Site ω → Vec2) :
    ∑ i ∈ S, ((upContacts ω i).map (fun p =>
      if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (vsub (f p.1) (f i)) else 0)).sum =
    ∑ i ∈ S, ((upContacts ω i).map (fun p =>
      if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (f i))).sum +
    ∑ i ∈ S, ((downContacts ω i).map (fun p =>
      if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (f i))).sum := by
  have hzero : ∑ i ∈ S,
      (((upContacts ω i).map (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (f i))).sum +
       ((downContacts ω i).map (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (f i))).sum) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h := equilibrium_dot ω i (f i)
    unfold incidentContacts at h
    simpa only [List.map_append, List.sum_append] using h
  rw [Finset.sum_add_distrib] at hzero
  have hup_split : ∀ i ∈ S,
      ((upContacts ω i).map (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (f i))).sum =
      ((upContacts ω i).map (fun p => if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (f i) else 0)).sum +
      ((upContacts ω i).map (fun p => if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (f i))).sum :=
    fun i _ => list_map_split_ite (upContacts ω i) (fun p => p.1 ∈ S) _
  have hdn_split : ∀ i ∈ S,
      ((downContacts ω i).map (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (f i))).sum =
      ((downContacts ω i).map (fun p => if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (f i) else 0)).sum +
      ((downContacts ω i).map (fun p => if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (f i))).sum :=
    fun i _ => list_map_split_ite (downContacts ω i) (fun p => p.1 ∈ S) _
  rw [Finset.sum_congr rfl hup_split, Finset.sum_congr rfl hdn_split,
      Finset.sum_add_distrib, Finset.sum_add_distrib] at hzero
  -- Rewrite internal up and down sums as double Finset sums via `lookupWeight`
  have hin_up :
      ∑ i ∈ S, ((upContacts ω i).map (fun p =>
        if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (f i) else 0)).sum =
      ∑ i ∈ S, ∑ j ∈ S, lookupWeight (upContacts ω i) j *
        dot (vsub (sitePos ω j) (sitePos ω i)) (f i) := by
    apply Finset.sum_congr rfl; intro i _
    exact list_sum_in_finset_eq_finset_sum (upContacts ω i) (upContacts_fst_nodup ω i) S
      (fun j w => w * dot (vsub (sitePos ω j) (sitePos ω i)) (f i)) (fun j => zero_mul _)
  have hin_dn :
      ∑ j ∈ S, ((downContacts ω j).map (fun p =>
        if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω j)) (f j) else 0)).sum =
      ∑ i ∈ S, ∑ j ∈ S, -(lookupWeight (upContacts ω i) j *
        dot (vsub (sitePos ω j) (sitePos ω i)) (f j)) := by
    have h1 :
        ∑ j ∈ S, ((downContacts ω j).map (fun p =>
          if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω j)) (f j) else 0)).sum =
        ∑ j ∈ S, ∑ i ∈ S, lookupWeight (downContacts ω j) i *
          dot (vsub (sitePos ω i) (sitePos ω j)) (f j) := by
      apply Finset.sum_congr rfl; intro j _
      exact list_sum_in_finset_eq_finset_sum (downContacts ω j) (downContacts_fst_nodup ω j) S
        (fun i w => w * dot (vsub (sitePos ω i) (sitePos ω j)) (f j)) (fun i => zero_mul _)
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [← lookupWeight_up_eq_down ω i j]
    unfold dot vsub; ring
  have hin_lhs :
      ∑ i ∈ S, ((upContacts ω i).map (fun p =>
        if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (vsub (f p.1) (f i)) else 0)).sum =
      ∑ i ∈ S, ∑ j ∈ S, lookupWeight (upContacts ω i) j *
        dot (vsub (sitePos ω j) (sitePos ω i)) (vsub (f j) (f i)) := by
    apply Finset.sum_congr rfl; intro i _
    exact list_sum_in_finset_eq_finset_sum (upContacts ω i) (upContacts_fst_nodup ω i) S
      (fun j w => w * dot (vsub (sitePos ω j) (sitePos ω i)) (vsub (f j) (f i))) (fun j => zero_mul _)
  have hpair :
      (∑ i ∈ S, ∑ j ∈ S, lookupWeight (upContacts ω i) j *
        dot (vsub (sitePos ω j) (sitePos ω i)) (f i)) +
      (∑ i ∈ S, ∑ j ∈ S, -(lookupWeight (upContacts ω i) j *
        dot (vsub (sitePos ω j) (sitePos ω i)) (f j))) =
      -(∑ i ∈ S, ∑ j ∈ S, lookupWeight (upContacts ω i) j *
        dot (vsub (sitePos ω j) (sitePos ω i)) (vsub (f j) (f i))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    unfold dot vsub; ring
  rw [hin_lhs]
  rw [hin_up, hin_dn] at hzero
  linarith

/-! ### Section 3: Rectangular Boxes, Macroscopic Trace = 0, and Perimeter Stretch Bound -/

lemma blockCellSites_nodup (ω : ℤ → Bool) (n m : ℤ) : (blockCellSites ω n m).Nodup := by
  unfold blockCellSites
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine (List.nodup_finRange _).map ?_
    intro a b h
    simp only [Site.mk.injEq, true_and, and_true] at h
    exact Fin.ext h
  · refine (List.nodup_finRange _).map ?_
    intro a b h
    simp only [Site.mk.injEq, true_and, and_true] at h
    exact Fin.ext h
  · intro x hx y hy hxy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨a, _, rfl⟩
    rcases hy with ⟨b, _, rfl⟩
    have := congrArg Site.isD hxy
    simp at this

lemma mem_blockCellSites_iff (ω : ℤ → Bool) (n m : ℤ) (i : Site ω) :
    i ∈ blockCellSites ω n m ↔ i.blk = n ∧ i.horz = m := by
  unfold blockCellSites
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> exact ⟨rfl, rfl⟩
  · rintro ⟨hblk, hhorz⟩
    rcases i with ⟨ni, isD, k, hk, mi⟩
    dsimp only at hblk hhorz
    subst hblk; subst hhorz
    cases isD
    · left; exact ⟨⟨k, hk⟩, rfl⟩
    · right; exact ⟨⟨k, hk⟩, rfl⟩

/-- Finite rectangular box of sites covering blocks `n ∈ [a, b)` and horizontal periods `m ∈ [c, d)`. -/
def boxSites (ω : ℤ → Bool) (a b c d : ℤ) : Finset (Site ω) :=
  ((Finset.Ico a b) ×ˢ (Finset.Ico c d)).biUnion (fun p => (blockCellSites ω p.1 p.2).toFinset)

lemma mem_boxSites (ω : ℤ → Bool) (a b c d : ℤ) (i : Site ω) :
    i ∈ boxSites ω a b c d ↔ a ≤ i.blk ∧ i.blk < b ∧ c ≤ i.horz ∧ i.horz < d := by
  unfold boxSites
  simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Ico, List.mem_toFinset,
    mem_blockCellSites_iff]
  constructor
  · rintro ⟨⟨n, m⟩, ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hblk, hhorz⟩
    rw [hblk, hhorz]; exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨ha, hb, hc, hd⟩
    exact ⟨(i.blk, i.horz), ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, rfl, rfl⟩

lemma sum_boxSites (ω : ℤ → Bool) (a b c d : ℤ) (g : Site ω → ℝ) :
    ∑ i ∈ boxSites ω a b c d, g i =
    ∑ n ∈ Finset.Ico a b, ∑ m ∈ Finset.Ico c d, ((blockCellSites ω n m).map g).sum := by
  unfold boxSites
  rw [Finset.sum_biUnion]
  · rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro n _
    apply Finset.sum_congr rfl; intro m _
    rw [List.sum_toFinset _ (blockCellSites_nodup ω n m)]
  · intro p _ q _ hpq
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hip hiq
    simp only [List.mem_toFinset, mem_blockCellSites_iff] at hip hiq
    exact hpq (Prod.ext (hip.1.symm.trans hiq.1) (hip.2.symm.trans hiq.2))

lemma upContacts_step_bounds {ω : ℤ → Bool} {i j : Site ω} {w : ℝ}
    (h : (j, w) ∈ upContacts ω i) :
    i.blk ≤ j.blk ∧ j.blk ≤ i.blk + 1 ∧ i.horz - 1 ≤ j.horz ∧ j.horz ≤ i.horz + 1 := by
  rcases i with ⟨n, isD, k, hk, m⟩
  unfold upContacts at h; dsimp only at h
  cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at h <;>
  · rcases h with ((((h1 | h2) | h3) | h4) | h5) <;>
    · split_ifs at * <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at *
      all_goals (try exact False.elim ‹False›)
      all_goals (rcases ‹_ ∧ _› with ⟨rfl, rfl⟩; dsimp only; omega)

lemma downContacts_step_bounds {ω : ℤ → Bool} {i j : Site ω} {w : ℝ}
    (h : (j, w) ∈ downContacts ω i) :
    i.blk - 1 ≤ j.blk ∧ j.blk ≤ i.blk ∧ i.horz - 1 ≤ j.horz ∧ j.horz ≤ i.horz + 1 := by
  have hup := (mem_upContacts_iff_mem_downContacts ω j i w).mpr h
  have hb := upContacts_step_bounds hup
  omega

lemma upContacts_length_le (ω : ℤ → Bool) (i : Site ω) : (upContacts ω i).length ≤ 5 := by
  rcases i with ⟨n, isD, k, hk, m⟩
  unfold upContacts; dsimp only
  cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_append] <;>
    (repeat' split_ifs) <;> simp

lemma downContacts_length_le (ω : ℤ → Bool) (i : Site ω) : (downContacts ω i).length ≤ 5 := by
  rcases i with ⟨n, isD, k, hk, m⟩
  unfold downContacts; dsimp only
  cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_append] <;>
    (repeat' split_ifs) <;> simp

lemma blockCellSites_length_le (ω : ℤ → Bool) (n m : ℤ) : (blockCellSites ω n m).length ≤ 18 := by
  unfold blockCellSites
  simp only [List.length_append, List.length_map, List.length_finRange]
  have := blockH_le_nine (ω n)
  omega

lemma sum_blockHeight_Ico (ω : ℤ → Bool) (a : ℤ) (K : ℕ) :
    ∑ n ∈ Finset.Ico a (a + K), blockHeight (ω n) = blockBaseY ω (a + K) - blockBaseY ω a := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : a + ↑(K + 1) = (a + ↑K) + 1 := by push_cast; ring
    rw [h1, Ico_int_add_one a (a + ↑K) (by omega),
        Finset.sum_insert (by simp), ih, blockBaseY_succ]
    ring

/-- Sum of `dot e (v j - v i)` over all upward contacts starting in slab cell `(n, isD, m)`. -/
noncomputable def cellStretch (ω : ℤ → Bool) (v : Site ω → Vec2) (n : ℤ) (isD : Bool) (m : ℤ) : ℝ :=
  ((List.finRange (blockH (ω n))).map (fun k =>
    ((upContacts ω ⟨n, isD, k.val, k.isLt, m⟩).map (fun p =>
      dot (vsub (sitePos ω p.1) (sitePos ω ⟨n, isD, k.val, k.isLt, m⟩))
          (vsub (v p.1) (v ⟨n, isD, k.val, k.isLt, m⟩)))).sum)).sum

/-- Individual contact stretch `δ_v(i, j) = ⟨pos(j) - pos(i), v(j) - v(i)⟩`. -/
noncomputable def edgeStretch (ω : ℤ → Bool) (v : Site ω → Vec2) (i j : Site ω) : ℝ :=
  dot (vsub (sitePos ω j) (sitePos ω i)) (vsub (v j) (v i))

/-- Individual contact rotation angle `θ_v(i, j) = ⟨J(pos(j) - pos(i)), v(j) - v(i)⟩`. -/
noncomputable def edgeRot (ω : ℤ → Bool) (v : Site ω → Vec2) (i j : Site ω) : ℝ :=
  dot (rot90 (vsub (sitePos ω j) (sitePos ω i))) (vsub (v j) (v i))

private lemma list_sum_nonneg_of_mem {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    linarith

private lemma single_le_list_sum_of_nonneg {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ x ∈ l, 0 ≤ f x) {a : α} (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hat
    · have ht := list_sum_nonneg_of_mem t f (fun x hx => h x (List.mem_cons_of_mem a hx))
      linarith
    · have hb := h b (List.mem_cons_self ..)
      have hrec := ih (fun x hx => h x (List.mem_cons_of_mem b hx)) hat
      linarith

lemma edgeStretch_nonneg_of_flex {ω : ℤ → Bool} {v : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) v) {i j : Site ω} {w : ℝ}
    (h : (j, w) ∈ upContacts ω i) :
    0 ≤ edgeStretch ω (fun s => v (sitePos ω s)) i j :=
  hf (sitePos ω i) (sitePos ω j) (mem_upContacts_isContact h).1

lemma cellStretch_nonneg {ω : ℤ → Bool} {v : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) v) (n : ℤ) (isD : Bool) (m : ℤ) :
    0 ≤ cellStretch ω (fun s => v (sitePos ω s)) n isD m := by
  unfold cellStretch
  apply list_sum_nonneg_of_mem
  intro k _
  apply list_sum_nonneg_of_mem
  intro p hp
  exact edgeStretch_nonneg_of_flex hf hp

lemma edgeStretch_le_cellStretch {ω : ℤ → Bool} {v : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) v) {i j : Site ω} {w : ℝ}
    (h : (j, w) ∈ upContacts ω i) :
    edgeStretch ω (fun s => v (sitePos ω s)) i j ≤
      cellStretch ω (fun s => v (sitePos ω s)) i.blk i.isD i.horz := by
  rcases i with ⟨n, isD, k, hk, m⟩
  let g : Fin (blockH (ω n)) → ℝ := fun k' =>
    ((upContacts ω ⟨n, isD, k'.val, k'.isLt, m⟩).map (fun p =>
      edgeStretch ω (fun s => v (sitePos ω s)) ⟨n, isD, k'.val, k'.isLt, m⟩ p.1)).sum
  have h1 : edgeStretch ω (fun s => v (sitePos ω s)) ⟨n, isD, k, hk, m⟩ j ≤ g ⟨k, hk⟩ :=
    single_le_list_sum_of_nonneg (upContacts ω ⟨n, isD, k, hk, m⟩)
      (fun p => edgeStretch ω (fun s => v (sitePos ω s)) ⟨n, isD, k, hk, m⟩ p.1)
      (fun p hp => edgeStretch_nonneg_of_flex hf hp) h
  have h2 : g ⟨k, hk⟩ ≤ ((List.finRange (blockH (ω n))).map g).sum :=
    single_le_list_sum_of_nonneg (List.finRange (blockH (ω n))) g
      (fun k' _ => list_sum_nonneg_of_mem _ _ (fun p hp => edgeStretch_nonneg_of_flex hf hp))
      (List.mem_finRange ⟨k, hk⟩)
  exact le_trans h1 h2

private lemma abs_dot_unit_le (e u : Vec2) (he : normSq e = 1) (M : ℝ) (hu : normSq u ≤ M) :
    |dot e u| ≤ 1 + M := by
  unfold normSq dot at he hu
  unfold dot
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (e.1 - u.1), sq_nonneg (e.2 - u.2),
    sq_nonneg (e.1 + u.1), sq_nonneg (e.2 + u.2)]

private lemma abs_dot_unit_mulVec_le (e : Vec2) (he : normSq e = 1) (A : Mat2) :
    |dot e (A.mulVec e)| ≤ |A.a11| + |A.a12| + |A.a21| + |A.a22| := by
  unfold normSq dot at he
  have he1 : |e.1| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg e.2]
  have he2 : |e.2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg e.1]
  have h11 : |e.1 * (A.a11 * e.1)| ≤ |A.a11| := by
    rw [abs_mul, abs_mul]
    have h0 : |e.1| * |e.1| ≤ 1 := by nlinarith [abs_nonneg e.1]
    nlinarith [abs_nonneg A.a11, abs_nonneg e.1]
  have h12 : |e.1 * (A.a12 * e.2)| ≤ |A.a12| := by
    rw [abs_mul, abs_mul]
    have h0 : |e.1| * |e.2| ≤ 1 := by nlinarith [abs_nonneg e.1, abs_nonneg e.2]
    nlinarith [abs_nonneg A.a12, abs_nonneg e.1, abs_nonneg e.2]
  have h21 : |e.2 * (A.a21 * e.1)| ≤ |A.a21| := by
    rw [abs_mul, abs_mul]
    have h0 : |e.2| * |e.1| ≤ 1 := by nlinarith [abs_nonneg e.1, abs_nonneg e.2]
    nlinarith [abs_nonneg A.a21, abs_nonneg e.1, abs_nonneg e.2]
  have h22 : |e.2 * (A.a22 * e.2)| ≤ |A.a22| := by
    rw [abs_mul, abs_mul]
    have h0 : |e.2| * |e.2| ≤ 1 := by nlinarith [abs_nonneg e.2]
    nlinarith [abs_nonneg A.a22, abs_nonneg e.2]
  have heq : dot e (A.mulVec e) =
      e.1 * (A.a11 * e.1) + e.1 * (A.a12 * e.2) + e.2 * (A.a21 * e.1) + e.2 * (A.a22 * e.2) := by
    unfold dot Mat2.mulVec; ring
  rw [heq]
  have := abs_add_le (e.1 * (A.a11 * e.1) + e.1 * (A.a12 * e.2) + e.2 * (A.a21 * e.1)) (e.2 * (A.a22 * e.2))
  have := abs_add_le (e.1 * (A.a11 * e.1) + e.1 * (A.a12 * e.2)) (e.2 * (A.a21 * e.1))
  have := abs_add_le (e.1 * (A.a11 * e.1)) (e.1 * (A.a12 * e.2))
  linarith

private lemma list_sum_le_const_mul_length {α : Type*} (l : List α) (f : α → ℝ) (C : ℝ)
    (h : ∀ x ∈ l, f x ≤ C) : (l.map f).sum ≤ (l.length : ℝ) * C := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    linarith

/-- Core macroscopic box inequality: on the box `[0, K) × [0, K)`, the weighted internal
stretch sum is bounded above by `√3 · K · L · (Y_K - Y_0) · tr(A) + O(K)`. -/
theorem box_weighted_stretch_bound (ω : ℤ → Bool) (A : Mat2) (u : Vec2 → Vec2) (M : ℝ)
    (hu : ∀ p ∈ Sigma7Packing ω, normSq (u p) ≤ M)
    (hflex : IsInfinitesimalFlex (Sigma7Packing ω) (fun p => vadd (A.mulVec p) (u p))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 2 ≤ K →
      ∑ i ∈ boxSites ω 0 K 0 K, ((upContacts ω i).map (fun p =>
        if p.1 ∈ boxSites ω 0 K 0 K then
          p.2 * edgeStretch ω (fun s => vadd (A.mulVec (sitePos ω s)) (u (sitePos ω s))) i p.1
        else 0)).sum ≤
      s3 * (K : ℝ) * L * (blockBaseY ω K - blockBaseY ω 0) * A.trace + C * (K : ℝ) := by
  have hM : 0 ≤ M := le_trans (normSq_nonneg (u (sitePos ω ⟨0, false, 0, by have := blockH_ge_six (ω 0); omega, 0⟩)))
    (hu _ ⟨_, rfl⟩)
  set B : ℝ := 3 * (|A.a11| + |A.a12| + |A.a21| + |A.a22| + 1 + M)
  have hB : 0 ≤ B := by positivity
  refine ⟨4 * (270 * B), by positivity, fun K hK => ?_⟩
  set S := boxSites ω 0 K 0 K
  set v : Site ω → Vec2 := fun s => vadd (A.mulVec (sitePos ω s)) (u (sitePos ω s))
  set us : Site ω → Vec2 := fun s => u (sitePos ω s)
  -- Split `edgeStretch v = dot e (A e) + dot e (u j - u i)`
  have hsplit :
      ∑ i ∈ S, ((upContacts ω i).map (fun p =>
        if p.1 ∈ S then p.2 * edgeStretch ω v i p.1 else 0)).sum =
      (∑ i ∈ S, ((upContacts ω i).map (fun p =>
        p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))).sum) -
      (∑ i ∈ S, ((upContacts ω i).map (fun p =>
        if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))).sum) +
      (∑ i ∈ S, ((upContacts ω i).map (fun p =>
        if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
          (vsub (us p.1) (us i)) else 0)).sum) := by
    have hper : ∀ i ∈ S,
        ((upContacts ω i).map (fun p => if p.1 ∈ S then p.2 * edgeStretch ω v i p.1 else 0)).sum =
        ((upContacts ω i).map (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))).sum -
        ((upContacts ω i).map (fun p => if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))).sum +
        ((upContacts ω i).map (fun p => if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
          (vsub (us p.1) (us i)) else 0)).sum := by
      intro i _
      have hs := list_map_split_ite (upContacts ω i) (fun p => p.1 ∈ S)
        (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))
      have hadd : ∀ l : List (Site ω × ℝ),
          (l.map (fun p => if p.1 ∈ S then p.2 * edgeStretch ω v i p.1 else 0)).sum =
          (l.map (fun p => if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
            (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))) else 0)).sum +
          (l.map (fun p => if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
            (vsub (us p.1) (us i)) else 0)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          split_ifs
          · have hlin : edgeStretch ω v i a.1 =
                dot (vsub (sitePos ω a.1) (sitePos ω i)) (A.mulVec (vsub (sitePos ω a.1) (sitePos ω i))) +
                dot (vsub (sitePos ω a.1) (sitePos ω i)) (vsub (us a.1) (us i)) := by
              unfold edgeStretch v us dot vadd vsub Mat2.mulVec; ring
            rw [hlin]; ring
          · ring
      linarith [hadd (upContacts ω i)]
    rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- Evaluate the first (bulk stress) sum using `block_stress_isotropic`
  have hbulk :
      ∑ i ∈ S, ((upContacts ω i).map (fun p =>
        p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))).sum =
      s3 * (K : ℝ) * L * (blockBaseY ω K - blockBaseY ω 0) * A.trace := by
    rw [sum_boxSites]
    have hcell : ∀ n ∈ Finset.Ico (0 : ℤ) (K : ℤ),
        ∑ m ∈ Finset.Ico (0 : ℤ) (K : ℤ), ((blockCellSites ω n m).map (fun i =>
          ((upContacts ω i).map (fun p =>
            p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
              (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))).sum)).sum =
        (K : ℝ) * (s3 * (L * blockHeight (ω n)) * A.trace) := by
      intro n _
      have h1 : ∀ m ∈ Finset.Ico (0 : ℤ) (K : ℤ),
          ((blockCellSites ω n m).map (fun i =>
            ((upContacts ω i).map (fun p =>
              p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
                (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))).sum)).sum =
          s3 * (L * blockHeight (ω n)) * A.trace := fun m _ => block_stress_isotropic ω n m A
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Int.card_Ico, sub_zero,
          Int.toNat_natCast, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hcell, ← Finset.mul_sum]
    have hfac : ∑ n ∈ Finset.Ico (0 : ℤ) (K : ℤ), s3 * (L * blockHeight (ω n)) * A.trace =
        (s3 * L * A.trace) * ∑ n ∈ Finset.Ico (0 : ℤ) (K : ℤ), blockHeight (ω n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _; ring
    rw [hfac]
    have hsumH := sum_blockHeight_Ico ω 0 K
    simp only [zero_add] at hsumH
    rw [hsumH]; ring
  -- Apply `finset_work_boundary` to `us`
  have hwork := finset_work_boundary ω S us
  rw [hsplit, hbulk, hwork]
  -- Bound the three boundary sums on `S`
  have hw_le3 : ∀ w : ℝ, w ≤ 7 * s2 / 4 → w ≤ 3 := by
    intro w hw; linarith [s2_bounds.2]
  have hterm_bnd : ∀ i ∈ S,
      -((upContacts ω i).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
            (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))).sum +
      ((upContacts ω i).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (us i))).sum +
      ((downContacts ω i).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (us i))).sum ≤
      if (i.blk = 0 ∨ i.blk = (K : ℤ) - 1 ∨ i.horz = 0 ∨ i.horz = (K : ℤ) - 1) then 15 * B else 0 := by
    intro i hi
    have hi_box := (mem_boxSites ω 0 K 0 K i).mp hi
    by_cases hbnd : i.blk = 0 ∨ i.blk = (K : ℤ) - 1 ∨ i.horz = 0 ∨ i.horz = (K : ℤ) - 1
    · simp only [hbnd, ↓reduceIte]
      have h1 : -((upContacts ω i).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
            (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))).sum ≤ 5 * B := by
        have hneg : -((upContacts ω i).map (fun p =>
            if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
              (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))).sum =
            ((upContacts ω i).map (fun p =>
              -(if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
                (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i)))))).sum :=
          list_map_neg_sum _ _
        rw [hneg]
        have hle := list_sum_le_const_mul_length (upContacts ω i)
          (fun p => -(if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
            (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))) B (by
            rintro ⟨j, wt⟩ hm
            split_ifs
            · linarith
            · have hc := mem_upContacts_isContact hm
              have he : normSq (vsub (sitePos ω j) (sitePos ω i)) = 1 := by
                have := hc.1.2.2; rw [distSq_symm] at this; exact this
              have habs := abs_dot_unit_mulVec_le _ he A
              have hwt0 : 0 ≤ wt := by linarith [hc.2.1]
              have hwt3 : wt ≤ 3 := hw_le3 wt hc.2.2
              have hle1 : -dot (vsub (sitePos ω j) (sitePos ω i))
                  (A.mulVec (vsub (sitePos ω j) (sitePos ω i))) ≤
                  |A.a11| + |A.a12| + |A.a21| + |A.a22| := by linarith [(abs_le.mp habs).1]
              have hle2 : wt * (-dot (vsub (sitePos ω j) (sitePos ω i))
                  (A.mulVec (vsub (sitePos ω j) (sitePos ω i)))) ≤ B := by
                have : 0 ≤ |A.a11| + |A.a12| + |A.a21| + |A.a22| := by positivity
                have : wt * (-dot (vsub (sitePos ω j) (sitePos ω i))
                    (A.mulVec (vsub (sitePos ω j) (sitePos ω i)))) ≤
                    3 * (|A.a11| + |A.a12| + |A.a21| + |A.a22|) := by nlinarith
                unfold B; linarith
              linarith)
        have hlen : ((upContacts ω i).length : ℝ) ≤ 5 := by exact_mod_cast upContacts_length_le ω i
        nlinarith
      have h2 : ((upContacts ω i).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (us i))).sum ≤ 5 * B := by
        have hle := list_sum_le_const_mul_length (upContacts ω i)
          (fun p => if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (us i)) B (by
          rintro ⟨j, wt⟩ hm
          split_ifs
          · exact hB
          · have hc := mem_upContacts_isContact hm
            have he : normSq (vsub (sitePos ω j) (sitePos ω i)) = 1 := by
              have := hc.1.2.2; rw [distSq_symm] at this; exact this
            have habs := abs_dot_unit_le _ (us i) he M (hu _ ⟨i, rfl⟩)
            have hwt0 : 0 ≤ wt := by linarith [hc.2.1]
            have hwt3 : wt ≤ 3 := hw_le3 wt hc.2.2
            have : wt * dot (vsub (sitePos ω j) (sitePos ω i)) (us i) ≤ 3 * (1 + M) := by
              nlinarith [(abs_le.mp habs).2]
            unfold B; linarith [abs_nonneg A.a11, abs_nonneg A.a12, abs_nonneg A.a21, abs_nonneg A.a22])
        have hlen : ((upContacts ω i).length : ℝ) ≤ 5 := by exact_mod_cast upContacts_length_le ω i
        nlinarith
      have h3 : ((downContacts ω i).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (us i))).sum ≤ 5 * B := by
        have hle := list_sum_le_const_mul_length (downContacts ω i)
          (fun p => if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (us i)) B (by
          rintro ⟨j, wt⟩ hm
          split_ifs
          · exact hB
          · have hc := mem_downContacts_isContact hm
            have he : normSq (vsub (sitePos ω j) (sitePos ω i)) = 1 := by
              have := hc.1.2.2; rw [distSq_symm] at this; exact this
            have habs := abs_dot_unit_le _ (us i) he M (hu _ ⟨i, rfl⟩)
            have hwt0 : 0 ≤ wt := by linarith [hc.2.1]
            have hwt3 : wt ≤ 3 := hw_le3 wt hc.2.2
            have : wt * dot (vsub (sitePos ω j) (sitePos ω i)) (us i) ≤ 3 * (1 + M) := by
              nlinarith [(abs_le.mp habs).2]
            unfold B; linarith [abs_nonneg A.a11, abs_nonneg A.a12, abs_nonneg A.a21, abs_nonneg A.a22])
        have hlen : ((downContacts ω i).length : ℝ) ≤ 5 := by exact_mod_cast downContacts_length_le ω i
        nlinarith
      linarith
    · simp only [hbnd, ↓reduceIte]
      have hup_in : ∀ p ∈ upContacts ω i, p.1 ∈ S := by
        rintro ⟨j, wt⟩ hm
        have hs := upContacts_step_bounds hm
        rw [mem_boxSites]; dsimp only; omega
      have hdn_in : ∀ p ∈ downContacts ω i, p.1 ∈ S := by
        rintro ⟨j, wt⟩ hm
        have hs := downContacts_step_bounds hm
        rw [mem_boxSites]; dsimp only; omega
      have hzero_list : ∀ (l : List (Site ω × ℝ)) (f : Site ω × ℝ → ℝ),
          (∀ p ∈ l, p.1 ∈ S) → (l.map (fun p => if p.1 ∈ S then 0 else f p)).sum = 0 := by
        intro l f hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, hl a (List.mem_cons_self ..), ↓reduceIte, zero_add]
          exact ih (fun p hp => hl p (List.mem_cons_of_mem a hp))
      rw [hzero_list (upContacts ω i) _ hup_in,
          hzero_list (upContacts ω i) _ hup_in,
          hzero_list (downContacts ω i) _ hdn_in]
      norm_num
  have hsum_bnd :
      -(∑ i ∈ S, ((upContacts ω i).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
            (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))).sum) +
      (∑ i ∈ S, ((upContacts ω i).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (us i))).sum) +
      (∑ i ∈ S, ((downContacts ω i).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (us i))).sum) ≤
      4 * (270 * B) * (K : ℝ) := by
    have hcomb :
        -(∑ i ∈ S, ((upContacts ω i).map (fun p =>
            if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
              (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))).sum) +
        (∑ i ∈ S, ((upContacts ω i).map (fun p =>
            if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (us i))).sum) +
        (∑ i ∈ S, ((downContacts ω i).map (fun p =>
            if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (us i))).sum) ≤
        ∑ i ∈ S, if (i.blk = 0 ∨ i.blk = (K : ℤ) - 1 ∨ i.horz = 0 ∨ i.horz = (K : ℤ) - 1) then 15 * B else 0 := by
      have hre :
          -(∑ i ∈ S, ((upContacts ω i).map (fun p =>
              if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
                (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))).sum) +
          (∑ i ∈ S, ((upContacts ω i).map (fun p =>
              if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (us i))).sum) +
          (∑ i ∈ S, ((downContacts ω i).map (fun p =>
              if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (us i))).sum) =
          ∑ i ∈ S,
            (-((upContacts ω i).map (fun p =>
                if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
                  (A.mulVec (vsub (sitePos ω p.1) (sitePos ω i))))).sum +
            ((upContacts ω i).map (fun p =>
                if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (us i))).sum +
            ((downContacts ω i).map (fun p =>
                if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (us i))).sum) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [hre]
      exact Finset.sum_le_sum hterm_bnd
    refine le_trans hcomb ?_
    rw [sum_boxSites]
    have hcell_le : ∀ n ∈ Finset.Ico (0 : ℤ) (K : ℤ), ∀ m ∈ Finset.Ico (0 : ℤ) (K : ℤ),
        ((blockCellSites ω n m).map (fun i =>
          if (i.blk = 0 ∨ i.blk = (K : ℤ) - 1 ∨ i.horz = 0 ∨ i.horz = (K : ℤ) - 1) then 15 * B else 0)).sum ≤
        ((if n = 0 then (270 * B) else 0) + (if n = (K : ℤ) - 1 then (270 * B) else 0)) +
        ((if m = 0 then (270 * B) else 0) + (if m = (K : ℤ) - 1 then (270 * B) else 0)) := by
      intro n _ m _
      have hlen : ((blockCellSites ω n m).length : ℝ) ≤ 18 := by
        exact_mod_cast blockCellSites_length_le ω n m
      by_cases hnm : n = 0 ∨ n = (K : ℤ) - 1 ∨ m = 0 ∨ m = (K : ℤ) - 1
      · have hle := list_sum_le_const_mul_length (blockCellSites ω n m)
          (fun i => if (i.blk = 0 ∨ i.blk = (K : ℤ) - 1 ∨ i.horz = 0 ∨ i.horz = (K : ℤ) - 1) then 15 * B else 0)
          (15 * B) (by intro i _; split_ifs <;> linarith)
        have h270 : ((blockCellSites ω n m).length : ℝ) * (15 * B) ≤ 270 * B := by nlinarith
        rcases hnm with rfl | rfl | rfl | rfl <;>
          (simp only [↓reduceIte]; split_ifs <;> linarith)
      · have h0 : ((blockCellSites ω n m).map (fun i =>
            if (i.blk = 0 ∨ i.blk = (K : ℤ) - 1 ∨ i.horz = 0 ∨ i.horz = (K : ℤ) - 1) then 15 * B else 0)).sum = 0 := by
          apply list_map_eq_zero_of_all_zero
          intro i hi
          have hm := (mem_blockCellSites_iff ω n m i).mp hi
          rw [if_neg]; rw [hm.1, hm.2]; exact hnm
        rw [h0]
        split_ifs <;> linarith
    have hstep1 :
        ∑ n ∈ Finset.Ico (0 : ℤ) (K : ℤ), ∑ m ∈ Finset.Ico (0 : ℤ) (K : ℤ),
          ((blockCellSites ω n m).map (fun i =>
            if (i.blk = 0 ∨ i.blk = (K : ℤ) - 1 ∨ i.horz = 0 ∨ i.horz = (K : ℤ) - 1) then 15 * B else 0)).sum ≤
        ∑ n ∈ Finset.Ico (0 : ℤ) (K : ℤ), ∑ m ∈ Finset.Ico (0 : ℤ) (K : ℤ),
          (((if n = 0 then (270 * B) else 0) + (if n = (K : ℤ) - 1 then (270 * B) else 0)) +
           ((if m = 0 then (270 * B) else 0) + (if m = (K : ℤ) - 1 then (270 * B) else 0))) :=
      Finset.sum_le_sum (fun n hn => Finset.sum_le_sum (fun m hm => hcell_le n hn m hm))
    refine le_trans hstep1 ?_
    have h0mem : (0 : ℤ) ∈ Finset.Ico (0 : ℤ) (K : ℤ) := by simp; omega
    have hKmem : ((K : ℤ) - 1) ∈ Finset.Ico (0 : ℤ) (K : ℤ) := by simp; omega
    have hcard : ((Finset.Ico (0 : ℤ) (K : ℤ)).card : ℝ) = (K : ℝ) := by
      simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, Finset.sum_ite_eq',
      h0mem, hKmem, ↓reduceIte, ← Finset.mul_sum]
    ring_nf; linarith
  linarith

/-- Any non-volume-increasing (`tr(A) ≤ 0`) global infinitesimal flex must be volume-preserving
(`tr(A) = 0`), and its total interior stretch on `[0, K) × [0, K)` is `O(K)`. -/
theorem global_flex_trace_zero_and_stretch_bound (ω : ℤ → Bool) (A : Mat2) (u : Vec2 → Vec2) (M : ℝ)
    (htr : A.trace ≤ 0)
    (hu : ∀ p ∈ Sigma7Packing ω, normSq (u p) ≤ M)
    (hflex : IsInfinitesimalFlex (Sigma7Packing ω) (fun p => vadd (A.mulVec p) (u p))) :
    A.trace = 0 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 3 ≤ K →
      ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 1), ∑ m ∈ Finset.Ico (1 : ℤ) ((K : ℤ) - 1),
        (cellStretch ω (fun s => vadd (A.mulVec (sitePos ω s)) (u (sitePos ω s))) n false m +
         cellStretch ω (fun s => vadd (A.mulVec (sitePos ω s)) (u (sitePos ω s))) n true m) ≤
      C * (K : ℝ) := by
  obtain ⟨C, hC0, hbox⟩ := box_weighted_stretch_bound ω A u M hu hflex
  set v : Site ω → Vec2 := fun s => vadd (A.mulVec (sitePos ω s)) (u (sitePos ω s))
  have hlhs_nonneg : ∀ K : ℕ,
      0 ≤ ∑ i ∈ boxSites ω 0 K 0 K, ((upContacts ω i).map (fun p =>
        if p.1 ∈ boxSites ω 0 K 0 K then p.2 * edgeStretch ω v i p.1 else 0)).sum := by
    intro K
    apply Finset.sum_nonneg; intro i _
    apply list_sum_nonneg_of_mem; rintro ⟨j, wt⟩ hm
    split_ifs
    · have hc := mem_upContacts_isContact hm
      have hst := edgeStretch_nonneg_of_flex hflex hm
      have hwt : 0 ≤ wt := by linarith [hc.2.1]
      exact mul_nonneg hwt hst
    · exact le_rfl
  -- Step 1: deduce `A.trace = 0`
  have htr0 : A.trace = 0 := by
    by_contra hne
    have hlt : A.trace < 0 := lt_of_le_of_ne htr hne
    have hpos : 0 < -(s3 * L * hA * A.trace) := by
      have : 0 < s3 * L * hA := mul_pos (mul_pos s3_pos L_pos) hA_pos
      nlinarith
    obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (C / (-(s3 * L * hA * A.trace)) + 1))
    have hK2 : 2 ≤ K := by
      have : (2 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
      exact_mod_cast le_of_lt this
    have hKbig : C / (-(s3 * L * hA * A.trace)) < (K : ℝ) := by
      have : C / (-(s3 * L * hA * A.trace)) + 1 < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
      linarith
    have hmul : C < (K : ℝ) * (-(s3 * L * hA * A.trace)) := (div_lt_iff₀ hpos).mp hKbig
    have hY : (K : ℝ) * hA ≤ blockBaseY ω K - blockBaseY ω 0 := by
      simpa using blockBaseY_add_nat_ge ω 0 K
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hterm : s3 * (K : ℝ) * L * (blockBaseY ω K - blockBaseY ω 0) * A.trace ≤
        s3 * (K : ℝ) * L * ((K : ℝ) * hA) * A.trace := by
      have h1 : 0 ≤ s3 * (K : ℝ) * L :=
        mul_nonneg (mul_nonneg (le_of_lt s3_pos) (Nat.cast_nonneg K)) (le_of_lt L_pos)
      have h2 : s3 * (K : ℝ) * L * ((K : ℝ) * hA) ≤
          s3 * (K : ℝ) * L * (blockBaseY ω K - blockBaseY ω 0) :=
        mul_le_mul_of_nonneg_left hY h1
      nlinarith
    have hle := le_trans (hlhs_nonneg K) (hbox K hK2)
    nlinarith
  refine ⟨htr0, 2 * C, by linarith, fun K hK => ?_⟩
  have hK2 : 2 ≤ K := by omega
  have hbound := hbox K hK2
  rw [htr0, mul_zero, zero_add] at hbound
  -- Every site in `[0, K-1) × [1, K-1)` has all its upward contacts inside `[0, K) × [0, K)`,
  -- and every weight is `≥ 1/2`.
  have hhalf :
      (1 / 2 : ℝ) * (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 1), ∑ m ∈ Finset.Ico (1 : ℤ) ((K : ℤ) - 1),
        (cellStretch ω v n false m + cellStretch ω v n true m)) ≤
      ∑ i ∈ boxSites ω 0 K 0 K, ((upContacts ω i).map (fun p =>
        if p.1 ∈ boxSites ω 0 K 0 K then p.2 * edgeStretch ω v i p.1 else 0)).sum := by
    have hsub : boxSites ω 0 ((K : ℤ) - 1) 1 ((K : ℤ) - 1) ⊆ boxSites ω 0 K 0 K := by
      intro i hi
      rw [mem_boxSites] at hi ⊢; omega
    have hsub_le :
        ∑ i ∈ boxSites ω 0 ((K : ℤ) - 1) 1 ((K : ℤ) - 1),
          ((upContacts ω i).map (fun p =>
            if p.1 ∈ boxSites ω 0 K 0 K then p.2 * edgeStretch ω v i p.1 else 0)).sum ≤
        ∑ i ∈ boxSites ω 0 K 0 K,
          ((upContacts ω i).map (fun p =>
            if p.1 ∈ boxSites ω 0 K 0 K then p.2 * edgeStretch ω v i p.1 else 0)).sum := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro i _ _
      apply list_sum_nonneg_of_mem; rintro ⟨j, wt⟩ hm
      split_ifs
      · exact mul_nonneg (by linarith [(mem_upContacts_isContact hm).2.1])
          (edgeStretch_nonneg_of_flex hflex hm)
      · exact le_rfl
    refine le_trans ?_ hsub_le
    rw [sum_boxSites, Finset.mul_sum]
    apply Finset.sum_le_sum; intro n hn
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro m hm
    rw [Finset.mem_Ico] at hn hm
    unfold blockCellSites cellStretch
    simp only [List.map_append, List.sum_append, List.map_map]
    have hslab : ∀ isD : Bool,
        (1 / 2 : ℝ) * ((List.finRange (blockH (ω n))).map (fun k =>
          ((upContacts ω ⟨n, isD, k.val, k.isLt, m⟩).map (fun p =>
            edgeStretch ω v ⟨n, isD, k.val, k.isLt, m⟩ p.1)).sum)).sum ≤
        ((List.finRange (blockH (ω n))).map (fun k =>
          ((upContacts ω ⟨n, isD, k.val, k.isLt, m⟩).map (fun p =>
            if p.1 ∈ boxSites ω 0 K 0 K then
              p.2 * edgeStretch ω v ⟨n, isD, k.val, k.isLt, m⟩ p.1 else 0)).sum)).sum := by
      intro isD
      have hmul_list : ∀ (l : List (Fin (blockH (ω n)))) (f g : Fin (blockH (ω n)) → ℝ),
          (∀ x ∈ l, (1 / 2 : ℝ) * f x ≤ g x) → (1 / 2 : ℝ) * (l.map f).sum ≤ (l.map g).sum := by
        intro l f g hfg
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          have ha := hfg a (List.mem_cons_self ..)
          have ht := ih (fun x hx => hfg x (List.mem_cons_of_mem a hx))
          linarith
      apply hmul_list
      intro k _
      have hmul_up : ∀ (l : List (Site ω × ℝ)),
          (∀ p ∈ l, p ∈ upContacts ω ⟨n, isD, k.val, k.isLt, m⟩) →
          (1 / 2 : ℝ) * (l.map (fun p => edgeStretch ω v ⟨n, isD, k.val, k.isLt, m⟩ p.1)).sum ≤
          (l.map (fun p => if p.1 ∈ boxSites ω 0 K 0 K then
            p.2 * edgeStretch ω v ⟨n, isD, k.val, k.isLt, m⟩ p.1 else 0)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          have ha := hl a (List.mem_cons_self ..)
          have hstep := upContacts_step_bounds ha
          have ha_in : a.1 ∈ boxSites ω 0 K 0 K := by
            rw [mem_boxSites]; dsimp only at hstep; omega
          simp only [ha_in, ↓reduceIte]
          have hc := mem_upContacts_isContact ha
          have hst := edgeStretch_nonneg_of_flex hflex ha
          have ht := ih (fun p hp => hl p (List.mem_cons_of_mem a hp))
          nlinarith [hc.2.1]
      exact hmul_up _ (fun _ hp => hp)
    have hU := hslab false
    have hD := hslab true
    change (1 / 2 : ℝ) * (((List.finRange (blockH (ω n))).map (fun k =>
      ((upContacts ω ⟨n, false, k.val, k.isLt, m⟩).map (fun p =>
        edgeStretch ω v ⟨n, false, k.val, k.isLt, m⟩ p.1)).sum)).sum +
      ((List.finRange (blockH (ω n))).map (fun k =>
      ((upContacts ω ⟨n, true, k.val, k.isLt, m⟩).map (fun p =>
        edgeStretch ω v ⟨n, true, k.val, k.isLt, m⟩ p.1)).sum)).sum) ≤
      ((List.finRange (blockH (ω n))).map (fun k =>
      ((upContacts ω ⟨n, false, k.val, k.isLt, m⟩).map (fun p =>
        if p.1 ∈ boxSites ω 0 K 0 K then
          p.2 * edgeStretch ω v ⟨n, false, k.val, k.isLt, m⟩ p.1 else 0)).sum)).sum +
      ((List.finRange (blockH (ω n))).map (fun k =>
      ((upContacts ω ⟨n, true, k.val, k.isLt, m⟩).map (fun p =>
        if p.1 ∈ boxSites ω 0 K 0 K then
          p.2 * edgeStretch ω v ⟨n, true, k.val, k.isLt, m⟩ p.1 else 0)).sum)).sum
    linarith
  linarith

/-! ### Section 4: Quantitative Triangle, Slab, and Grain-Boundary Rigidity -/

/-- Exact orthonormal decomposition `d = ⟨e, d⟩ e + ⟨J e, d⟩ J e` for any unit vector `e`. -/
lemma vec_decomp_unit (e d : Vec2) (he : normSq e = 1) :
    d = vadd (vsmul (dot e d) e) (vsmul (dot (rot90 e) d) (rot90 e)) := by
  unfold normSq dot at he
  unfold vadd vsmul dot rot90
  ext
  · dsimp
    calc d.1 = (e.1 * e.1 + e.2 * e.2) * d.1 := by rw [he, one_mul]
      _ = (e.1 * d.1 + e.2 * d.2) * e.1 + (-e.2 * d.1 + e.1 * d.2) * -e.2 := by ring
  · dsimp
    calc d.2 = (e.1 * e.1 + e.2 * e.2) * d.2 := by rw [he, one_mul]
      _ = (e.1 * d.1 + e.2 * d.2) * e.2 + (-e.2 * d.1 + e.1 * d.2) * e.1 := by ring

lemma dot_b1U_b2U : dot b1U b2U = -1 / 2 := by
  unfold dot b1U b2U; have hs7 := s7_ne_zero; field_simp [hs7]; nlinarith [s3_sq, s7_sq]

lemma dot_b1U_rot90_b2U : dot b1U (rot90 b2U) = s3 / 2 := by
  unfold dot rot90 b1U b2U; have hs7 := s7_ne_zero; field_simp [hs7]; rw [s7_sq]; ring

lemma dot_b1D_b2D : dot b1D b2D = -1 / 2 := by
  unfold dot b1D b2D; have hs7 := s7_ne_zero; field_simp [hs7]; nlinarith [s3_sq, s7_sq]

lemma dot_b1D_rot90_b2D : dot b1D (rot90 b2D) = -s3 / 2 := by
  unfold dot rot90 b1D b2D; have hs7 := s7_ne_zero; field_simp [hs7]; rw [s7_sq]; ring

/-- Exact quantitative rotation transfer across any equilateral triangle with unit edges
`e1 + e2 = e3`, `⟨e1, e2⟩ = -1/2`, `⟨e1, J e2⟩ = s √3 / 2` (`s² = 1`). -/
lemma equilateral_tri_rot (e1 e2 e3 d1 d2 d3 : Vec2) (s : ℝ)
    (hs : s ^ 2 = 1) (he1 : normSq e1 = 1) (he2 : normSq e2 = 1)
    (hsum_e : vadd e1 e2 = e3) (hdot : dot e1 e2 = -1 / 2)
    (hcross : dot e1 (rot90 e2) = s * s3 / 2)
    (hsum_d : vadd d1 d2 = d3) :
    let δ1 := dot e1 d1; let δ2 := dot e2 d2; let δ3 := dot e3 d3
    let θ1 := dot (rot90 e1) d1; let θ2 := dot (rot90 e2) d2; let θ3 := dot (rot90 e3) d3
    θ2 - θ1 = s * (2 * δ3 - δ1 - δ2) / s3 ∧
    θ3 - θ1 = s * (δ3 + δ1 - 2 * δ2) / s3 ∧
    θ3 - θ2 = s * (2 * δ1 - δ2 - δ3) / s3 := by
  dsimp only
  have hdecomp1 := vec_decomp_unit e1 d1 he1
  have hdecomp2 := vec_decomp_unit e2 d2 he2
  have he3 : normSq e3 = 1 := by
    rw [← hsum_e]
    simp only [normSq, dot, vadd] at he1 he2 hdot ⊢; linarith
  have hdecomp3 := vec_decomp_unit e3 d3 he3
  -- Inner products among `e1, e2, e3` and their `rot90`s
  have h21_rot : dot e2 (rot90 e1) = -(s * s3 / 2) := by
    have : dot e2 (rot90 e1) = -dot e1 (rot90 e2) := by unfold dot rot90; ring
    linarith
  have h31 : dot e3 e1 = 1 / 2 := by
    rw [← hsum_e]; simp only [dot, vadd, normSq] at he1 hdot ⊢; linarith
  have h32 : dot e3 e2 = 1 / 2 := by
    rw [← hsum_e]; simp only [dot, vadd, normSq] at he2 hdot ⊢; linarith
  have h31_rot : dot e3 (rot90 e1) = -(s * s3 / 2) := by
    rw [← hsum_e]
    have : dot (vadd e1 e2) (rot90 e1) = dot e1 (rot90 e1) + dot e2 (rot90 e1) := by
      unfold dot vadd rot90; ring
    rw [this, dot_rot90_self, zero_add, h21_rot]
  have h32_rot : dot e3 (rot90 e2) = s * s3 / 2 := by
    rw [← hsum_e]
    have : dot (vadd e1 e2) (rot90 e2) = dot e1 (rot90 e2) + dot e2 (rot90 e2) := by
      unfold dot vadd rot90; ring
    rw [this, dot_rot90_self, add_zero, hcross]
  have h23_rot : dot e2 (rot90 e3) = -(s * s3 / 2) := by
    have : dot e2 (rot90 e3) = -dot e3 (rot90 e2) := by unfold dot rot90; ring
    linarith
  -- Equation 1: `dot e3 (d1 + d2) = dot e3 d3`
  have heq1 : dot e3 d3 = (1 / 2) * (dot e1 d1 + dot e2 d2) +
      (s * s3 / 2) * (dot (rot90 e2) d2 - dot (rot90 e1) d1) := by
    have h : dot e3 d3 = dot e3 d1 + dot e3 d2 := by
      rw [← hsum_d, dot_vadd_right]
    rw [h]
    conv_lhs => rw [hdecomp1, hdecomp2]
    simp only [dot_vadd_right, dot_vsmul_right, h31, h32, h31_rot, h32_rot]
    ring
  -- Equation 2: `dot e2 (d1 + d2) = dot e2 d3`
  have heq2 : (1 / 2) * dot e3 d3 - (s * s3 / 2) * dot (rot90 e3) d3 =
      -(1 / 2) * dot e1 d1 - (s * s3 / 2) * dot (rot90 e1) d1 + dot e2 d2 := by
    have h : dot e2 d3 = dot e2 d1 + dot e2 d2 := by
      rw [← hsum_d, dot_vadd_right]
    have hlhs : dot e2 d3 = (1 / 2) * dot e3 d3 - (s * s3 / 2) * dot (rot90 e3) d3 := by
      conv_lhs => rw [hdecomp3]
      simp only [dot_vadd_right, dot_vsmul_right, dot_comm e2 e3, h32, h23_rot]; ring
    have hrhs1 : dot e2 d1 = -(1 / 2) * dot e1 d1 - (s * s3 / 2) * dot (rot90 e1) d1 := by
      conv_lhs => rw [hdecomp1]
      simp only [dot_vadd_right, dot_vsmul_right, dot_comm e2 e1, hdot, h21_rot]; ring
    linarith
  have hs3 := s3_ne_zero
  have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
  have h12 : dot (rot90 e2) d2 - dot (rot90 e1) d1 =
      s * (2 * dot e3 d3 - dot e1 d1 - dot e2 d2) / s3 := by
    field_simp [hs3]
    have hmul : s * s3 * (dot (rot90 e2) d2 - dot (rot90 e1) d1) =
        2 * dot e3 d3 - dot e1 d1 - dot e2 d2 := by linarith
    calc (dot (rot90 e2) d2 - dot (rot90 e1) d1) * s3
        = s ^ 2 * ((dot (rot90 e2) d2 - dot (rot90 e1) d1) * s3) := by rw [hs, one_mul]
      _ = s * (s * s3 * (dot (rot90 e2) d2 - dot (rot90 e1) d1)) := by ring
      _ = s * (2 * dot e3 d3 - dot e1 d1 - dot e2 d2) := by rw [hmul]
  have h13 : dot (rot90 e3) d3 - dot (rot90 e1) d1 =
      s * (dot e3 d3 + dot e1 d1 - 2 * dot e2 d2) / s3 := by
    field_simp [hs3]
    have hmul : s * s3 * (dot (rot90 e3) d3 - dot (rot90 e1) d1) =
        dot e3 d3 + dot e1 d1 - 2 * dot e2 d2 := by linarith
    calc (dot (rot90 e3) d3 - dot (rot90 e1) d1) * s3
        = s ^ 2 * ((dot (rot90 e3) d3 - dot (rot90 e1) d1) * s3) := by rw [hs, one_mul]
      _ = s * (s * s3 * (dot (rot90 e3) d3 - dot (rot90 e1) d1)) := by ring
      _ = s * (dot e3 d3 + dot e1 d1 - 2 * dot e2 d2) := by rw [hmul]
  refine ⟨h12, h13, ?_⟩
  rw [show dot (rot90 e3) d3 - dot (rot90 e2) d2 =
      (dot (rot90 e3) d3 - dot (rot90 e1) d1) - (dot (rot90 e2) d2 - dot (rot90 e1) d1) by ring,
      h12, h13]
  ring

/-- Helper: if `|x| = |s * expr / s3|` with `s² = 1` and `0 ≤ a, b, c ≤ R`, then `|x| ≤ 6 * R`. -/
private lemma tri_rot_abs_bound {s a b c R : ℝ} (hs : s ^ 2 = 1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (ha : a ≤ R) (hb : b ≤ R) (hc : c ≤ R) :
    |s * (2 * a - b - c) / s3| ≤ 6 * R := by
  have hs_abs : |s| = 1 := by
    have := sq_abs s; rw [hs] at this
    nlinarith [abs_nonneg s]
  have hs3_gt1 : 1 < s3 := by linarith [s3_bounds.1]
  have hnum : |2 * a - b - c| ≤ 2 * R := by
    rw [abs_le]; constructor <;> linarith
  calc |s * (2 * a - b - c) / s3|
      = |s| * |2 * a - b - c| / s3 := by
        rw [abs_div, abs_mul, abs_of_pos s3_pos]
    _ = |2 * a - b - c| / s3 := by rw [hs_abs, one_mul]
    _ ≤ |2 * a - b - c| := div_le_self (abs_nonneg _) (le_of_lt hs3_gt1)
    _ ≤ 2 * R := hnum
    _ ≤ 6 * R := by linarith

private lemma tri_rot_abs_bound' {s a b c R : ℝ} (hs : s ^ 2 = 1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (ha : a ≤ R) (hb : b ≤ R) (hc : c ≤ R) :
    |s * (a + b - 2 * c) / s3| ≤ 6 * R := by
  have heq : a + b - 2 * c = -(2 * c - a - b) := by ring
  rw [heq, mul_neg, neg_div, abs_neg]
  exact tri_rot_abs_bound hs hc0 ha0 hb0 hc ha hb

/-- Shorthand for a site's canonical upward `b1`, `b2`, `b3` rotation angles. -/
noncomputable def rotB1U (ω : ℤ → Bool) (v : Site ω → Vec2) (n : ℤ) (k : ℕ)
    (hk : k + 1 < blockH (ω n)) (m : ℤ) : ℝ :=
  edgeRot ω v ⟨n, false, k, by omega, m⟩ ⟨n, false, k + 1, hk, m⟩

noncomputable def rotB2U (ω : ℤ → Bool) (v : Site ω → Vec2) (n : ℤ) (k : ℕ)
    (hk : k + 2 < blockH (ω n)) (m : ℤ) : ℝ :=
  edgeRot ω v ⟨n, false, k, by omega, m⟩ ⟨n, false, k + 2, hk, m + 1⟩

noncomputable def rotB3U (ω : ℤ → Bool) (v : Site ω → Vec2) (n : ℤ) (k : ℕ)
    (hk : k + 3 < blockH (ω n)) (m : ℤ) : ℝ :=
  edgeRot ω v ⟨n, false, k, by omega, m⟩ ⟨n, false, k + 3, hk, m + 1⟩

noncomputable def rotB1D (ω : ℤ → Bool) (v : Site ω → Vec2) (n : ℤ) (k : ℕ)
    (hk : k + 1 < blockH (ω n)) (m : ℤ) : ℝ :=
  edgeRot ω v ⟨n, true, k, by omega, m⟩ ⟨n, true, k + 1, hk, m⟩

noncomputable def rotB2D (ω : ℤ → Bool) (v : Site ω → Vec2) (n : ℤ) (k : ℕ)
    (hk : k + 2 < blockH (ω n)) (m : ℤ) : ℝ :=
  edgeRot ω v ⟨n, true, k, by omega, m⟩ ⟨n, true, k + 2, hk, m - 1⟩

noncomputable def rotB3D (ω : ℤ → Bool) (v : Site ω → Vec2) (n : ℤ) (k : ℕ)
    (hk : k + 3 < blockH (ω n)) (m : ℤ) : ℝ :=
  edgeRot ω v ⟨n, true, k, by omega, m⟩ ⟨n, true, k + 3, hk, m - 1⟩

/-- Canonical reference rotation angles of U-slab and D-slab at block `n`, column `m`. -/
noncomputable def θU (ω : ℤ → Bool) (v : Site ω → Vec2) (n m : ℤ) : ℝ :=
  rotB1U ω v n 0 (by have := blockH_ge_six (ω n); omega) m

noncomputable def θD (ω : ℤ → Bool) (v : Site ω → Vec2) (n m : ℤ) : ℝ :=
  rotB1D ω v n 0 (by have := blockH_ge_six (ω n); omega) m

/-- Quantitative diamond lemma in a `U`-slab: all 5 edges of diamond `D_U(k, m)` have rotation
angles within `12 * (sU n m + sU n (m+1))` of the diagonal `b3U(k, m)`. -/
lemma U_diamond_bounds {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n : ℤ) (k : ℕ)
    (hk : k + 3 < blockH (ω n)) (m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let R := cellStretch ω v n false m + cellStretch ω v n false (m + 1)
    |rotB1U ω v n k (by omega) m - rotB3U ω v n k hk m| ≤ 6 * R ∧
    |rotB2U ω v n (k + 1) (by omega) m - rotB3U ω v n k hk m| ≤ 6 * R ∧
    |rotB2U ω v n k (by omega) m - rotB3U ω v n k hk m| ≤ 6 * R ∧
    |rotB1U ω v n (k + 2) (by omega) (m + 1) - rotB3U ω v n k hk m| ≤ 6 * R := by
  dsimp only
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  set R := cellStretch ω v n false m + cellStretch ω v n false (m + 1)
  have hRm : 0 ≤ cellStretch ω v n false m := cellStretch_nonneg hf n false m
  have hRm1 : 0 ≤ cellStretch ω v n false (m + 1) := cellStretch_nonneg hf n false (m + 1)
  -- Active contact memberships
  have hm_b1k : (⟨n, false, k + 1, by omega, m⟩, wInt (ω n) k 1) ∈
      upContacts ω ⟨n, false, k, by omega, m⟩ := by unfold upContacts; simp [show k + 1 < blockH (ω n) by omega]
  have hm_b2k1 : (⟨n, false, k + 3, hk, m + 1⟩, wInt (ω n) (k + 1) 2) ∈
      upContacts ω ⟨n, false, k + 1, by omega, m⟩ := by unfold upContacts; simp [hk]
  have hm_b3k : (⟨n, false, k + 3, hk, m + 1⟩, wInt (ω n) k 3) ∈
      upContacts ω ⟨n, false, k, by omega, m⟩ := by unfold upContacts; simp [hk]
  have hm_b2k : (⟨n, false, k + 2, by omega, m + 1⟩, wInt (ω n) k 2) ∈
      upContacts ω ⟨n, false, k, by omega, m⟩ := by unfold upContacts; simp [show k + 2 < blockH (ω n) by omega]
  have hm_b1k2 : (⟨n, false, k + 3, hk, m + 1⟩, wInt (ω n) (k + 2) 1) ∈
      upContacts ω ⟨n, false, k + 2, by omega, m + 1⟩ := by unfold upContacts; simp [hk]
  -- Nonnegativity and ≤ R for all 5 edge stretches
  have hd_b1k_0 := edgeStretch_nonneg_of_flex hf hm_b1k
  have hd_b2k1_0 := edgeStretch_nonneg_of_flex hf hm_b2k1
  have hd_b3k_0 := edgeStretch_nonneg_of_flex hf hm_b3k
  have hd_b2k_0 := edgeStretch_nonneg_of_flex hf hm_b2k
  have hd_b1k2_0 := edgeStretch_nonneg_of_flex hf hm_b1k2
  have hd_b1k_R : edgeStretch ω v ⟨n, false, k, by omega, m⟩ ⟨n, false, k + 1, by omega, m⟩ ≤ R := by
    have := edgeStretch_le_cellStretch hf hm_b1k; dsimp only at this; linarith
  have hd_b2k1_R : edgeStretch ω v ⟨n, false, k + 1, by omega, m⟩ ⟨n, false, k + 3, hk, m + 1⟩ ≤ R := by
    have := edgeStretch_le_cellStretch hf hm_b2k1; dsimp only at this; linarith
  have hd_b3k_R : edgeStretch ω v ⟨n, false, k, by omega, m⟩ ⟨n, false, k + 3, hk, m + 1⟩ ≤ R := by
    have := edgeStretch_le_cellStretch hf hm_b3k; dsimp only at this; linarith
  have hd_b2k_R : edgeStretch ω v ⟨n, false, k, by omega, m⟩ ⟨n, false, k + 2, by omega, m + 1⟩ ≤ R := by
    have := edgeStretch_le_cellStretch hf hm_b2k; dsimp only at this; linarith
  have hd_b1k2_R : edgeStretch ω v ⟨n, false, k + 2, by omega, m + 1⟩ ⟨n, false, k + 3, hk, m + 1⟩ ≤ R := by
    have := edgeStretch_le_cellStretch hf hm_b1k2; dsimp only at this; linarith
  -- Triangle A: `(k,m) -b1U-> (k+1,m) -b2U-> (k+3,m+1)`
  have hTA := equilateral_tri_rot b1U b2U b3U
    (vsub (v ⟨n, false, k + 1, by omega, m⟩) (v ⟨n, false, k, by omega, m⟩))
    (vsub (v ⟨n, false, k + 3, hk, m + 1⟩) (v ⟨n, false, k + 1, by omega, m⟩))
    (vsub (v ⟨n, false, k + 3, hk, m + 1⟩) (v ⟨n, false, k, by omega, m⟩))
    1 (by norm_num) normSq_b1U normSq_b2U b1U_add_b2U dot_b1U_b2U
    (by simpa using dot_b1U_rot90_b2U) (by unfold vadd vsub; ext <;> dsimp <;> ring)
  -- Triangle B: `(k+2,m+1) -b1U-> (k+3,m+1)` and `(k,m) -b2U-> (k+2,m+1)`
  have hTB := equilateral_tri_rot b1U b2U b3U
    (vsub (v ⟨n, false, k + 3, hk, m + 1⟩) (v ⟨n, false, k + 2, by omega, m + 1⟩))
    (vsub (v ⟨n, false, k + 2, by omega, m + 1⟩) (v ⟨n, false, k, by omega, m⟩))
    (vsub (v ⟨n, false, k + 3, hk, m + 1⟩) (v ⟨n, false, k, by omega, m⟩))
    1 (by norm_num) normSq_b1U normSq_b2U b1U_add_b2U dot_b1U_b2U
    (by simpa using dot_b1U_rot90_b2U) (by unfold vadd vsub; ext <;> dsimp <;> ring)
  -- Identify edge vectors with `b1U, b2U, b3U`
  have hp1 : vsub (sitePos ω ⟨n, false, k + 1, by omega, m⟩) (sitePos ω ⟨n, false, k, by omega, m⟩) = b1U :=
    sitePos_U_b1 ω n k (by omega) m
  have hp2 : vsub (sitePos ω ⟨n, false, k + 3, hk, m + 1⟩) (sitePos ω ⟨n, false, k + 1, by omega, m⟩) = b2U := by
    have := sitePos_U_b2 ω n (k + 1) (by omega) m; convert this
  have hp3 : vsub (sitePos ω ⟨n, false, k + 3, hk, m + 1⟩) (sitePos ω ⟨n, false, k, by omega, m⟩) = b3U :=
    sitePos_U_b3 ω n k hk m
  have hp4 : vsub (sitePos ω ⟨n, false, k + 2, by omega, m + 1⟩) (sitePos ω ⟨n, false, k, by omega, m⟩) = b2U :=
    sitePos_U_b2 ω n k (by omega) m
  have hp5 : vsub (sitePos ω ⟨n, false, k + 3, hk, m + 1⟩) (sitePos ω ⟨n, false, k + 2, by omega, m + 1⟩) = b1U := by
    have := sitePos_U_b1 ω n (k + 2) (by omega) (m + 1); convert this
  unfold edgeStretch at hd_b1k_0 hd_b2k1_0 hd_b3k_0 hd_b2k_0 hd_b1k2_0 hd_b1k_R hd_b2k1_R hd_b3k_R hd_b2k_R hd_b1k2_R
  rw [hp1] at hd_b1k_0 hd_b1k_R
  rw [hp2] at hd_b2k1_0 hd_b2k1_R
  rw [hp3] at hd_b3k_0 hd_b3k_R
  rw [hp4] at hd_b2k_0 hd_b2k_R
  rw [hp5] at hd_b1k2_0 hd_b1k2_R
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rotB1U rotB3U edgeRot; rw [hp1, hp3, abs_sub_comm, hTA.2.1]
    exact tri_rot_abs_bound' (by norm_num) hd_b3k_0 hd_b1k_0 hd_b2k1_0 hd_b3k_R hd_b1k_R hd_b2k1_R
  · unfold rotB2U rotB3U edgeRot
    have hp2' : vsub (sitePos ω ⟨n, false, k + 1 + 2, by omega, m + 1⟩) (sitePos ω ⟨n, false, k + 1, by omega, m⟩) = b2U :=
      sitePos_U_b2 ω n (k + 1) (by omega) m
    rw [hp2', hp3]
    have hv2 : v ⟨n, false, k + 1 + 2, by omega, m + 1⟩ = v ⟨n, false, k + 3, hk, m + 1⟩ := rfl
    rw [hv2, abs_sub_comm, hTA.2.2]
    exact tri_rot_abs_bound (by norm_num) hd_b1k_0 hd_b2k1_0 hd_b3k_0 hd_b1k_R hd_b2k1_R hd_b3k_R
  · unfold rotB2U rotB3U edgeRot; rw [hp4, hp3, abs_sub_comm, hTB.2.2]
    exact tri_rot_abs_bound (by norm_num) hd_b1k2_0 hd_b2k_0 hd_b3k_0 hd_b1k2_R hd_b2k_R hd_b3k_R
  · unfold rotB1U rotB3U edgeRot
    have hp5' : vsub (sitePos ω ⟨n, false, k + 2 + 1, by omega, m + 1⟩) (sitePos ω ⟨n, false, k + 2, by omega, m + 1⟩) = b1U :=
      sitePos_U_b1 ω n (k + 2) (by omega) (m + 1)
    rw [hp5', hp3]
    have hv5 : v ⟨n, false, k + 2 + 1, by omega, m + 1⟩ = v ⟨n, false, k + 3, hk, m + 1⟩ := rfl
    rw [hv5, abs_sub_comm, hTB.2.1]
    exact tri_rot_abs_bound' (by norm_num) hd_b3k_0 hd_b1k2_0 hd_b2k_0 hd_b3k_R hd_b1k2_R hd_b2k_R

/-- Quantitative diamond lemma in a `D`-slab (mirror image of `U_diamond_bounds`). -/
lemma D_diamond_bounds {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n : ℤ) (k : ℕ)
    (hk : k + 3 < blockH (ω n)) (m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let R := cellStretch ω v n true m + cellStretch ω v n true (m - 1)
    |rotB1D ω v n k (by omega) m - rotB3D ω v n k hk m| ≤ 6 * R ∧
    |rotB2D ω v n (k + 1) (by omega) m - rotB3D ω v n k hk m| ≤ 6 * R ∧
    |rotB2D ω v n k (by omega) m - rotB3D ω v n k hk m| ≤ 6 * R ∧
    |rotB1D ω v n (k + 2) (by omega) (m - 1) - rotB3D ω v n k hk m| ≤ 6 * R := by
  dsimp only
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  set R := cellStretch ω v n true m + cellStretch ω v n true (m - 1)
  have hRm : 0 ≤ cellStretch ω v n true m := cellStretch_nonneg hf n true m
  have hRm1 : 0 ≤ cellStretch ω v n true (m - 1) := cellStretch_nonneg hf n true (m - 1)
  have hm_b1k : (⟨n, true, k + 1, by omega, m⟩, wInt (ω n) k 1) ∈
      upContacts ω ⟨n, true, k, by omega, m⟩ := by unfold upContacts; simp [show k + 1 < blockH (ω n) by omega]
  have hm_b2k1 : (⟨n, true, k + 3, hk, m - 1⟩, wInt (ω n) (k + 1) 2) ∈
      upContacts ω ⟨n, true, k + 1, by omega, m⟩ := by unfold upContacts; simp [hk]
  have hm_b3k : (⟨n, true, k + 3, hk, m - 1⟩, wInt (ω n) k 3) ∈
      upContacts ω ⟨n, true, k, by omega, m⟩ := by unfold upContacts; simp [hk]
  have hm_b2k : (⟨n, true, k + 2, by omega, m - 1⟩, wInt (ω n) k 2) ∈
      upContacts ω ⟨n, true, k, by omega, m⟩ := by unfold upContacts; simp [show k + 2 < blockH (ω n) by omega]
  have hm_b1k2 : (⟨n, true, k + 3, hk, m - 1⟩, wInt (ω n) (k + 2) 1) ∈
      upContacts ω ⟨n, true, k + 2, by omega, m - 1⟩ := by unfold upContacts; simp [hk]
  have hd_b1k_0 := edgeStretch_nonneg_of_flex hf hm_b1k
  have hd_b2k1_0 := edgeStretch_nonneg_of_flex hf hm_b2k1
  have hd_b3k_0 := edgeStretch_nonneg_of_flex hf hm_b3k
  have hd_b2k_0 := edgeStretch_nonneg_of_flex hf hm_b2k
  have hd_b1k2_0 := edgeStretch_nonneg_of_flex hf hm_b1k2
  have hd_b1k_R : edgeStretch ω v ⟨n, true, k, by omega, m⟩ ⟨n, true, k + 1, by omega, m⟩ ≤ R := by
    have := edgeStretch_le_cellStretch hf hm_b1k; dsimp only at this; linarith
  have hd_b2k1_R : edgeStretch ω v ⟨n, true, k + 1, by omega, m⟩ ⟨n, true, k + 3, hk, m - 1⟩ ≤ R := by
    have := edgeStretch_le_cellStretch hf hm_b2k1; dsimp only at this; linarith
  have hd_b3k_R : edgeStretch ω v ⟨n, true, k, by omega, m⟩ ⟨n, true, k + 3, hk, m - 1⟩ ≤ R := by
    have := edgeStretch_le_cellStretch hf hm_b3k; dsimp only at this; linarith
  have hd_b2k_R : edgeStretch ω v ⟨n, true, k, by omega, m⟩ ⟨n, true, k + 2, by omega, m - 1⟩ ≤ R := by
    have := edgeStretch_le_cellStretch hf hm_b2k; dsimp only at this; linarith
  have hd_b1k2_R : edgeStretch ω v ⟨n, true, k + 2, by omega, m - 1⟩ ⟨n, true, k + 3, hk, m - 1⟩ ≤ R := by
    have := edgeStretch_le_cellStretch hf hm_b1k2; dsimp only at this; linarith
  have hTA := equilateral_tri_rot b1D b2D b3D
    (vsub (v ⟨n, true, k + 1, by omega, m⟩) (v ⟨n, true, k, by omega, m⟩))
    (vsub (v ⟨n, true, k + 3, hk, m - 1⟩) (v ⟨n, true, k + 1, by omega, m⟩))
    (vsub (v ⟨n, true, k + 3, hk, m - 1⟩) (v ⟨n, true, k, by omega, m⟩))
    (-1) (by norm_num) normSq_b1D normSq_b2D b1D_add_b2D dot_b1D_b2D
    (by rw [dot_b1D_rot90_b2D]; ring) (by unfold vadd vsub; ext <;> dsimp <;> ring)
  have hTB := equilateral_tri_rot b1D b2D b3D
    (vsub (v ⟨n, true, k + 3, hk, m - 1⟩) (v ⟨n, true, k + 2, by omega, m - 1⟩))
    (vsub (v ⟨n, true, k + 2, by omega, m - 1⟩) (v ⟨n, true, k, by omega, m⟩))
    (vsub (v ⟨n, true, k + 3, hk, m - 1⟩) (v ⟨n, true, k, by omega, m⟩))
    (-1) (by norm_num) normSq_b1D normSq_b2D b1D_add_b2D dot_b1D_b2D
    (by rw [dot_b1D_rot90_b2D]; ring) (by unfold vadd vsub; ext <;> dsimp <;> ring)
  have hp1 : vsub (sitePos ω ⟨n, true, k + 1, by omega, m⟩) (sitePos ω ⟨n, true, k, by omega, m⟩) = b1D :=
    sitePos_D_b1 ω n k (by omega) m
  have hp2 : vsub (sitePos ω ⟨n, true, k + 3, hk, m - 1⟩) (sitePos ω ⟨n, true, k + 1, by omega, m⟩) = b2D := by
    have := sitePos_D_b2 ω n (k + 1) (by omega) m; convert this
  have hp3 : vsub (sitePos ω ⟨n, true, k + 3, hk, m - 1⟩) (sitePos ω ⟨n, true, k, by omega, m⟩) = b3D :=
    sitePos_D_b3 ω n k hk m
  have hp4 : vsub (sitePos ω ⟨n, true, k + 2, by omega, m - 1⟩) (sitePos ω ⟨n, true, k, by omega, m⟩) = b2D :=
    sitePos_D_b2 ω n k (by omega) m
  have hp5 : vsub (sitePos ω ⟨n, true, k + 3, hk, m - 1⟩) (sitePos ω ⟨n, true, k + 2, by omega, m - 1⟩) = b1D := by
    have := sitePos_D_b1 ω n (k + 2) (by omega) (m - 1); convert this
  unfold edgeStretch at hd_b1k_0 hd_b2k1_0 hd_b3k_0 hd_b2k_0 hd_b1k2_0 hd_b1k_R hd_b2k1_R hd_b3k_R hd_b2k_R hd_b1k2_R
  rw [hp1] at hd_b1k_0 hd_b1k_R
  rw [hp2] at hd_b2k1_0 hd_b2k1_R
  rw [hp3] at hd_b3k_0 hd_b3k_R
  rw [hp4] at hd_b2k_0 hd_b2k_R
  rw [hp5] at hd_b1k2_0 hd_b1k2_R
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rotB1D rotB3D edgeRot; rw [hp1, hp3, abs_sub_comm, hTA.2.1]
    exact tri_rot_abs_bound' (by norm_num) hd_b3k_0 hd_b1k_0 hd_b2k1_0 hd_b3k_R hd_b1k_R hd_b2k1_R
  · unfold rotB2D rotB3D edgeRot
    have hp2' : vsub (sitePos ω ⟨n, true, k + 1 + 2, by omega, m - 1⟩) (sitePos ω ⟨n, true, k + 1, by omega, m⟩) = b2D :=
      sitePos_D_b2 ω n (k + 1) (by omega) m
    rw [hp2', hp3]
    have hv2 : v ⟨n, true, k + 1 + 2, by omega, m - 1⟩ = v ⟨n, true, k + 3, hk, m - 1⟩ := rfl
    rw [hv2, abs_sub_comm, hTA.2.2]
    exact tri_rot_abs_bound (by norm_num) hd_b1k_0 hd_b2k1_0 hd_b3k_0 hd_b1k_R hd_b2k1_R hd_b3k_R
  · unfold rotB2D rotB3D edgeRot; rw [hp4, hp3, abs_sub_comm, hTB.2.2]
    exact tri_rot_abs_bound (by norm_num) hd_b1k2_0 hd_b2k_0 hd_b3k_0 hd_b1k2_R hd_b2k_R hd_b3k_R
  · unfold rotB1D rotB3D edgeRot
    have hp5' : vsub (sitePos ω ⟨n, true, k + 2 + 1, by omega, m - 1⟩) (sitePos ω ⟨n, true, k + 2, by omega, m - 1⟩) = b1D :=
      sitePos_D_b1 ω n (k + 2) (by omega) (m - 1)
    rw [hp5', hp3]
    have hv5 : v ⟨n, true, k + 2 + 1, by omega, m - 1⟩ = v ⟨n, true, k + 3, hk, m - 1⟩ := rfl
    rw [hv5, abs_sub_comm, hTB.2.1]
    exact tri_rot_abs_bound' (by norm_num) hd_b3k_0 hd_b1k2_0 hd_b2k_0 hd_b3k_R hd_b1k2_R hd_b2k_R

/-- Vertical diamond chain in a `U`-slab: all `b2U(k, m)` (`k + 2 < H`) and `b1U(k, m)`
(`k + 3 < H`) and `b1U(k + 2, m + 1)` (`k + 3 < H`) stay within `O(sU n m + sU n (m+1))`
of `θU ω v n m`. -/
lemma U_slab_col_bounds {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let R := cellStretch ω v n false m + cellStretch ω v n false (m + 1)
    (∀ (k : ℕ) (hk : k + 2 < blockH (ω n)), |rotB2U ω v n k hk m - θU ω v n m| ≤ 84 * R) ∧
    (∀ (k : ℕ) (hk : k + 3 < blockH (ω n)), |rotB1U ω v n k (by omega) m - θU ω v n m| ≤ 96 * R) ∧
    (∀ (k : ℕ) (hk : k + 3 < blockH (ω n)), |rotB1U ω v n (k + 2) (by omega) (m + 1) - θU ω v n m| ≤ 96 * R) := by
  dsimp only
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  set R := cellStretch ω v n false m + cellStretch ω v n false (m + 1)
  have hR0 : 0 ≤ R := add_nonneg (cellStretch_nonneg hf n false m) (cellStretch_nonneg hf n false (m + 1))
  have hH6 := blockH_ge_six (ω n)
  have hH9 := blockH_le_nine (ω n)
  have hstep : ∀ (k : ℕ) (hk : k + 2 < blockH (ω n)),
      |rotB2U ω v n k hk m - rotB2U ω v n 0 (by omega) m| ≤ 12 * (k : ℝ) * R := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk3 : k + 3 < blockH (ω n) := by omega
      have hD := U_diamond_bounds hf n k hk3 m
      have hprev := ih (by omega)
      have hdiff : |rotB2U ω v n (k + 1) hk m - rotB2U ω v n k (by omega) m| ≤ 12 * R := by
        have h1 := hD.2.1; have h2 := hD.2.2.1
        have htri := abs_sub_le (rotB2U ω v n (k + 1) hk m) (rotB3U ω v n k hk3 m)
          (rotB2U ω v n k (by omega) m)
        rw [abs_sub_comm (rotB3U ω v n k hk3 m)] at htri
        linarith
      have htri := abs_sub_le (rotB2U ω v n (k + 1) hk m) (rotB2U ω v n k (by omega) m)
        (rotB2U ω v n 0 (by omega) m)
      push_cast; linarith
  have h0 : |rotB2U ω v n 0 (by omega) m - θU ω v n m| ≤ 12 * R := by
    have hD0 := U_diamond_bounds hf n 0 (by omega) m
    have htri := abs_sub_le (rotB2U ω v n 0 (by omega) m) (rotB3U ω v n 0 (by omega) m) (θU ω v n m)
    unfold θU at htri ⊢
    rw [abs_sub_comm (rotB3U ω v n 0 (by omega) m)] at htri
    linarith [hD0.1, hD0.2.2.1]
  have hb2 : ∀ (k : ℕ) (hk : k + 2 < blockH (ω n)), |rotB2U ω v n k hk m - θU ω v n m| ≤ 84 * R := by
    intro k hk
    have hk_le : (k : ℝ) ≤ 6 := by exact_mod_cast (by omega : k ≤ 6)
    have htri := abs_sub_le (rotB2U ω v n k hk m) (rotB2U ω v n 0 (by omega) m) (θU ω v n m)
    nlinarith [hstep k hk]
  refine ⟨hb2, ?_, ?_⟩
  · intro k hk
    have hD := U_diamond_bounds hf n k hk m
    have h1 : |rotB1U ω v n k (by omega) m - rotB2U ω v n k (by omega) m| ≤ 12 * R := by
      have htri := abs_sub_le (rotB1U ω v n k (by omega) m) (rotB3U ω v n k hk m)
        (rotB2U ω v n k (by omega) m)
      rw [abs_sub_comm (rotB3U ω v n k hk m)] at htri
      linarith [hD.1, hD.2.2.1]
    have htri := abs_sub_le (rotB1U ω v n k (by omega) m) (rotB2U ω v n k (by omega) m) (θU ω v n m)
    linarith [hb2 k (by omega)]
  · intro k hk
    have hD := U_diamond_bounds hf n k hk m
    have h1 : |rotB1U ω v n (k + 2) (by omega) (m + 1) - rotB2U ω v n k (by omega) m| ≤ 12 * R := by
      have htri := abs_sub_le (rotB1U ω v n (k + 2) (by omega) (m + 1)) (rotB3U ω v n k hk m)
        (rotB2U ω v n k (by omega) m)
      rw [abs_sub_comm (rotB3U ω v n k hk m)] at htri
      linarith [hD.2.2.2, hD.2.2.1]
    have htri := abs_sub_le (rotB1U ω v n (k + 2) (by omega) (m + 1)) (rotB2U ω v n k (by omega) m) (θU ω v n m)
    linarith [hb2 k (by omega)]

/-- Vertical diamond chain in a `D`-slab (exact mirror image of `U_slab_col_bounds`). -/
lemma D_slab_col_bounds {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let R := cellStretch ω v n true m + cellStretch ω v n true (m - 1)
    (∀ (k : ℕ) (hk : k + 2 < blockH (ω n)), |rotB2D ω v n k hk m - θD ω v n m| ≤ 84 * R) ∧
    (∀ (k : ℕ) (hk : k + 3 < blockH (ω n)), |rotB1D ω v n k (by omega) m - θD ω v n m| ≤ 96 * R) ∧
    (∀ (k : ℕ) (hk : k + 3 < blockH (ω n)), |rotB1D ω v n (k + 2) (by omega) (m - 1) - θD ω v n m| ≤ 96 * R) := by
  dsimp only
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  set R := cellStretch ω v n true m + cellStretch ω v n true (m - 1)
  have hR0 : 0 ≤ R := add_nonneg (cellStretch_nonneg hf n true m) (cellStretch_nonneg hf n true (m - 1))
  have hH6 := blockH_ge_six (ω n)
  have hH9 := blockH_le_nine (ω n)
  have hstep : ∀ (k : ℕ) (hk : k + 2 < blockH (ω n)),
      |rotB2D ω v n k hk m - rotB2D ω v n 0 (by omega) m| ≤ 12 * (k : ℝ) * R := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk3 : k + 3 < blockH (ω n) := by omega
      have hD := D_diamond_bounds hf n k hk3 m
      have hprev := ih (by omega)
      have hdiff : |rotB2D ω v n (k + 1) hk m - rotB2D ω v n k (by omega) m| ≤ 12 * R := by
        have htri := abs_sub_le (rotB2D ω v n (k + 1) hk m) (rotB3D ω v n k hk3 m)
          (rotB2D ω v n k (by omega) m)
        rw [abs_sub_comm (rotB3D ω v n k hk3 m)] at htri
        linarith [hD.2.1, hD.2.2.1]
      have htri := abs_sub_le (rotB2D ω v n (k + 1) hk m) (rotB2D ω v n k (by omega) m)
        (rotB2D ω v n 0 (by omega) m)
      push_cast; linarith
  have h0 : |rotB2D ω v n 0 (by omega) m - θD ω v n m| ≤ 12 * R := by
    have hD0 := D_diamond_bounds hf n 0 (by omega) m
    have htri := abs_sub_le (rotB2D ω v n 0 (by omega) m) (rotB3D ω v n 0 (by omega) m) (θD ω v n m)
    unfold θD at htri ⊢
    rw [abs_sub_comm (rotB3D ω v n 0 (by omega) m)] at htri
    linarith [hD0.1, hD0.2.2.1]
  have hb2 : ∀ (k : ℕ) (hk : k + 2 < blockH (ω n)), |rotB2D ω v n k hk m - θD ω v n m| ≤ 84 * R := by
    intro k hk
    have hk_le : (k : ℝ) ≤ 6 := by exact_mod_cast (by omega : k ≤ 6)
    have htri := abs_sub_le (rotB2D ω v n k hk m) (rotB2D ω v n 0 (by omega) m) (θD ω v n m)
    nlinarith [hstep k hk]
  refine ⟨hb2, ?_, ?_⟩
  · intro k hk
    have hD := D_diamond_bounds hf n k hk m
    have h1 : |rotB1D ω v n k (by omega) m - rotB2D ω v n k (by omega) m| ≤ 12 * R := by
      have htri := abs_sub_le (rotB1D ω v n k (by omega) m) (rotB3D ω v n k hk m)
        (rotB2D ω v n k (by omega) m)
      rw [abs_sub_comm (rotB3D ω v n k hk m)] at htri
      linarith [hD.1, hD.2.2.1]
    have htri := abs_sub_le (rotB1D ω v n k (by omega) m) (rotB2D ω v n k (by omega) m) (θD ω v n m)
    linarith [hb2 k (by omega)]
  · intro k hk
    have hD := D_diamond_bounds hf n k hk m
    have h1 : |rotB1D ω v n (k + 2) (by omega) (m - 1) - rotB2D ω v n k (by omega) m| ≤ 12 * R := by
      have htri := abs_sub_le (rotB1D ω v n (k + 2) (by omega) (m - 1)) (rotB3D ω v n k hk m)
        (rotB2D ω v n k (by omega) m)
      rw [abs_sub_comm (rotB3D ω v n k hk m)] at htri
      linarith [hD.2.2.2, hD.2.2.1]
    have htri := abs_sub_le (rotB1D ω v n (k + 2) (by omega) (m - 1)) (rotB2D ω v n k (by omega) m) (θD ω v n m)
    linarith [hb2 k (by omega)]

/-- Horizontal angle continuity across adjacent periods in U-slab and D-slab, plus ALL `b1` edges! -/
lemma U_slab_full_bounds {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let s := fun c => cellStretch ω v n false c
    |θU ω v n (m + 1) - θU ω v n m| ≤ 192 * (s m + s (m + 1) + s (m + 2)) ∧
    (∀ (k : ℕ) (hk : k + 1 < blockH (ω n)),
      |rotB1U ω v n k hk m - θU ω v n m| ≤ 288 * (s (m - 1) + s m + s (m + 1))) := by
  dsimp only
  have hH6 := blockH_ge_six (ω n)
  have hhorz : ∀ c : ℤ,
      |θU ω (fun s => vf (sitePos ω s)) n (c + 1) - θU ω (fun s => vf (sitePos ω s)) n c| ≤
      192 * (cellStretch ω (fun s => vf (sitePos ω s)) n false c +
             cellStretch ω (fun s => vf (sitePos ω s)) n false (c + 1) +
             cellStretch ω (fun s => vf (sitePos ω s)) n false (c + 2)) := by
    intro c
    have hc0 := (U_slab_col_bounds hf n c).2.2 0 (by omega)
    have hc1 := (U_slab_col_bounds hf n (c + 1)).2.1 2 (by omega)
    have h02 : (0 : ℕ) + 2 = 2 := rfl
    have hc12 : c + 1 + 1 = c + 2 := by omega
    rw [hc12] at hc1
    rw [abs_sub_comm] at hc1
    have htri := abs_sub_le (θU ω (fun s => vf (sitePos ω s)) n (c + 1))
      (rotB1U ω (fun s => vf (sitePos ω s)) n 2 (by omega) (c + 1))
      (θU ω (fun s => vf (sitePos ω s)) n c)
    have hs0 := cellStretch_nonneg hf n false c
    have hs1 := cellStretch_nonneg hf n false (c + 1)
    have hs2 := cellStretch_nonneg hf n false (c + 2)
    linarith
  refine ⟨hhorz m, fun k hk => ?_⟩
  have hs_1 := cellStretch_nonneg hf n false (m - 1)
  have hs0 := cellStretch_nonneg hf n false m
  have hs1 := cellStretch_nonneg hf n false (m + 1)
  by_cases hk2 : k < 2
  · have h := (U_slab_col_bounds hf n m).2.1 k (by omega)
    linarith
  · have hk_ge2 : 2 ≤ k := by omega
    have hk_eq : (k - 2) + 2 = k := by omega
    have hm_eq : (m - 1) + 1 = m := by omega
    have h1 := (U_slab_col_bounds hf n (m - 1)).2.2 (k - 2) (by omega)
    have h1' : |rotB1U ω (fun s => vf (sitePos ω s)) n k hk m -
        θU ω (fun s => vf (sitePos ω s)) n (m - 1)| ≤
        96 * (cellStretch ω (fun s => vf (sitePos ω s)) n false (m - 1) +
              cellStretch ω (fun s => vf (sitePos ω s)) n false m) := by
      have hr : rotB1U ω (fun s => vf (sitePos ω s)) n (k - 2 + 2) (by omega) (m - 1 + 1) =
          rotB1U ω (fun s => vf (sitePos ω s)) n k hk m := by
        unfold rotB1U; congr 1 <;> exact site_eq rfl rfl (by omega) (by omega)
      rw [hr, hm_eq] at h1; exact h1
    have h2 := hhorz (m - 1)
    have hm2 : (m - 1) + 2 = m + 1 := by omega
    rw [hm_eq, hm2, abs_sub_comm] at h2
    have htri := abs_sub_le (rotB1U ω (fun s => vf (sitePos ω s)) n k hk m)
      (θU ω (fun s => vf (sitePos ω s)) n (m - 1))
      (θU ω (fun s => vf (sitePos ω s)) n m)
    linarith

lemma D_slab_full_bounds {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let s := fun c => cellStretch ω v n true c
    |θD ω v n (m - 1) - θD ω v n m| ≤ 192 * (s (m - 2) + s (m - 1) + s m) ∧
    (∀ (k : ℕ) (hk : k + 1 < blockH (ω n)),
      |rotB1D ω v n k hk m - θD ω v n m| ≤ 288 * (s (m - 1) + s m + s (m + 1))) := by
  dsimp only
  have hH6 := blockH_ge_six (ω n)
  have hhorz : ∀ c : ℤ,
      |θD ω (fun s => vf (sitePos ω s)) n (c - 1) - θD ω (fun s => vf (sitePos ω s)) n c| ≤
      192 * (cellStretch ω (fun s => vf (sitePos ω s)) n true (c - 2) +
             cellStretch ω (fun s => vf (sitePos ω s)) n true (c - 1) +
             cellStretch ω (fun s => vf (sitePos ω s)) n true c) := by
    intro c
    have hc0 := (D_slab_col_bounds hf n c).2.2 0 (by omega)
    have hc1 := (D_slab_col_bounds hf n (c - 1)).2.1 2 (by omega)
    have hc2 : (c - 1) - 1 = c - 2 := by omega
    rw [hc2, abs_sub_comm] at hc1
    have htri := abs_sub_le (θD ω (fun s => vf (sitePos ω s)) n (c - 1))
      (rotB1D ω (fun s => vf (sitePos ω s)) n 2 (by omega) (c - 1))
      (θD ω (fun s => vf (sitePos ω s)) n c)
    have hs0 := cellStretch_nonneg hf n true (c - 2)
    have hs1 := cellStretch_nonneg hf n true (c - 1)
    have hs2 := cellStretch_nonneg hf n true c
    linarith
  refine ⟨hhorz m, fun k hk => ?_⟩
  have hs_1 := cellStretch_nonneg hf n true (m - 1)
  have hs0 := cellStretch_nonneg hf n true m
  have hs1 := cellStretch_nonneg hf n true (m + 1)
  by_cases hk2 : k < 2
  · have h := (D_slab_col_bounds hf n m).2.1 k (by omega)
    linarith
  · have hk_ge2 : 2 ≤ k := by omega
    have hm_eq : (m + 1) - 1 = m := by omega
    have h1 := (D_slab_col_bounds hf n (m + 1)).2.2 (k - 2) (by omega)
    have h1' : |rotB1D ω (fun s => vf (sitePos ω s)) n k hk m -
        θD ω (fun s => vf (sitePos ω s)) n (m + 1)| ≤
        96 * (cellStretch ω (fun s => vf (sitePos ω s)) n true (m + 1) +
              cellStretch ω (fun s => vf (sitePos ω s)) n true m) := by
      have hr : rotB1D ω (fun s => vf (sitePos ω s)) n (k - 2 + 2) (by omega) (m + 1 - 1) =
          rotB1D ω (fun s => vf (sitePos ω s)) n k hk m := by
        unfold rotB1D; congr 1 <;> exact site_eq rfl rfl (by omega) (by omega)
      rw [hr, hm_eq] at h1; exact h1
    have h2 := hhorz (m + 1)
    have hm2 : (m + 1) - 2 = m - 1 := by omega
    rw [hm_eq, hm2, abs_sub_comm] at h2
    have htri := abs_sub_le (rotB1D ω (fun s => vf (sitePos ω s)) n k hk m)
      (θD ω (fun s => vf (sitePos ω s)) n (m + 1))
      (θD ω (fun s => vf (sitePos ω s)) n m)
    linarith

/-- Local neighborhood stretch sum `Δ(n, m)` covering `blk ∈ {n, n+1}` and `horz ∈ {m-2..m+2}`. -/
noncomputable def nbhdStretch (ω : ℤ → Bool) (v : Site ω → Vec2) (n m : ℤ) : ℝ :=
  (cellStretch ω v n false (m - 2) + cellStretch ω v n false (m - 1) +
   cellStretch ω v n false m + cellStretch ω v n false (m + 1) +
   cellStretch ω v n false (m + 2)) +
  (cellStretch ω v n true (m - 2) + cellStretch ω v n true (m - 1) +
   cellStretch ω v n true m + cellStretch ω v n true (m + 1) +
   cellStretch ω v n true (m + 2)) +
  (cellStretch ω v (n + 1) false (m - 2) + cellStretch ω v (n + 1) false (m - 1) +
   cellStretch ω v (n + 1) false m + cellStretch ω v (n + 1) false (m + 1) +
   cellStretch ω v (n + 1) false (m + 2)) +
  (cellStretch ω v (n + 1) true (m - 2) + cellStretch ω v (n + 1) true (m - 1) +
   cellStretch ω v (n + 1) true m + cellStretch ω v (n + 1) true (m + 1) +
   cellStretch ω v (n + 1) true (m + 2))

lemma nbhdStretch_nonneg {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n m : ℤ) :
    0 ≤ nbhdStretch ω (fun s => vf (sitePos ω s)) n m := by
  unfold nbhdStretch
  have := cellStretch_nonneg hf
  linarith [this n false (m - 2), this n false (m - 1), this n false m,
    this n false (m + 1), this n false (m + 2),
    this n true (m - 2), this n true (m - 1), this n true m,
    this n true (m + 1), this n true (m + 2),
    this (n + 1) false (m - 2), this (n + 1) false (m - 1), this (n + 1) false m,
    this (n + 1) false (m + 1), this (n + 1) false (m + 2),
    this (n + 1) true (m - 2), this (n + 1) true (m - 1), this (n + 1) true m,
    this (n + 1) true (m + 1), this (n + 1) true (m + 2)]

/-- Bound on components of `d - θ * rot90(e)` for a unit vector `e` with `|e.1|, |e.2| ≤ 1`. -/
private lemma edge_dev_bound {e d : Vec2} {θ R : ℝ} (he : normSq e = 1)
    (hδ : |dot e d| ≤ R) (hθ : |dot (rot90 e) d - θ| ≤ R) :
    |(vsub d (vsmul θ (rot90 e))).1| ≤ 2 * R ∧
    |(vsub d (vsmul θ (rot90 e))).2| ≤ 2 * R := by
  have hd := vec_decomp_unit e d he
  have h1 : |e.1| ≤ 1 := by
    unfold normSq dot at he; rw [abs_le]; constructor <;> nlinarith [sq_nonneg e.2]
  have h2 : |e.2| ≤ 1 := by
    unfold normSq dot at he; rw [abs_le]; constructor <;> nlinarith [sq_nonneg e.1]
  have hsub1 : (vsub d (vsmul θ (rot90 e))).1 =
      dot e d * e.1 - (dot (rot90 e) d - θ) * e.2 := by
    have := congrArg Prod.fst hd
    simp only [vadd, vsmul, rot90, vsub] at this ⊢; linarith
  have hsub2 : (vsub d (vsmul θ (rot90 e))).2 =
      dot e d * e.2 + (dot (rot90 e) d - θ) * e.1 := by
    have := congrArg Prod.snd hd
    simp only [vadd, vsmul, rot90, vsub] at this ⊢; linarith
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) hδ
  rw [hsub1, hsub2]
  constructor
  · have ha := abs_sub (dot e d * e.1) ((dot (rot90 e) d - θ) * e.2)
    rw [abs_mul, abs_mul] at ha
    nlinarith [abs_nonneg (dot e d), abs_nonneg (dot (rot90 e) d - θ), abs_nonneg e.1, abs_nonneg e.2]
  · have ha := abs_add_le (dot e d * e.2) ((dot (rot90 e) d - θ) * e.1)
    rw [abs_mul, abs_mul] at ha
    nlinarith [abs_nonneg (dot e d), abs_nonneg (dot (rot90 e) d - θ), abs_nonneg e.1, abs_nonneg e.2]

/-- Exact 3-edge horizontal displacement vectors in `U` and `D`. -/
lemma b2U_sub_two_b1U : vsub b2U (vadd b1U b1U) = (L, 0) := by
  unfold vsub vadd b2U b1U L
  have hs7 := s7_ne_zero
  ext
  · dsimp; field_simp [hs7]; nlinarith [s7_sq]
  · dsimp; ring

lemma two_b1D_sub_b2D : vsub (vadd b1D b1D) b2D = (L, 0) := by
  unfold vsub vadd b1D b2D L
  have hs7 := s7_ne_zero
  ext
  · dsimp; field_simp [hs7]; nlinarith [s7_sq]
  · dsimp; ring

/-- Horizontal period step in a `U`-slab: for `k ∈ {0, 1, H-1}`,
`v(U(n, k, m+1)) - v(U(n, k, m)) = (0, L * θU(n, m)) + O(Δ)`. -/
lemma U_horiz_step_layer0 {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let h0 : 0 < blockH (ω n) := by have := blockH_ge_six (ω n); omega
    let dv := vsub (v ⟨n, false, 0, h0, m + 1⟩) (v ⟨n, false, 0, h0, m⟩)
    let Δ := cellStretch ω v n false m + cellStretch ω v n false (m + 1) + cellStretch ω v n false (m + 2)
    |dv.1| ≤ 3000 * Δ ∧ |dv.2 - L * θU ω v n m| ≤ 3000 * Δ := by
  dsimp only
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  have hH6 := blockH_ge_six (ω n)
  set Δ := cellStretch ω v n false m + cellStretch ω v n false (m + 1) + cellStretch ω v n false (m + 2)
  have hs0 := cellStretch_nonneg hf n false m
  have hs1 := cellStretch_nonneg hf n false (m + 1)
  have hs2 := cellStretch_nonneg hf n false (m + 2)
  set θ := θU ω v n m
  -- 3-edge path: `U(0,m) -b2U-> U(2,m+1) <-b1U- U(1,m+1) <-b1U- U(0,m+1)`
  set da := vsub (v ⟨n, false, 2, by omega, m + 1⟩) (v ⟨n, false, 0, by omega, m⟩)
  set db := vsub (v ⟨n, false, 2, by omega, m + 1⟩) (v ⟨n, false, 1, by omega, m + 1⟩)
  set dc := vsub (v ⟨n, false, 1, by omega, m + 1⟩) (v ⟨n, false, 0, by omega, m + 1⟩)
  have hm_a : (⟨n, false, 2, by omega, m + 1⟩, wInt (ω n) 0 2) ∈
      upContacts ω ⟨n, false, 0, by omega, m⟩ := by unfold upContacts; simp [show 0 + 2 < blockH (ω n) by omega]
  have hm_b : (⟨n, false, 2, by omega, m + 1⟩, wInt (ω n) 1 1) ∈
      upContacts ω ⟨n, false, 1, by omega, m + 1⟩ := by unfold upContacts; simp [show 1 + 1 < blockH (ω n) by omega]
  have hm_c : (⟨n, false, 1, by omega, m + 1⟩, wInt (ω n) 0 1) ∈
      upContacts ω ⟨n, false, 0, by omega, m + 1⟩ := by unfold upContacts; simp [show 0 + 1 < blockH (ω n) by omega]
  have hp_a : vsub (sitePos ω ⟨n, false, 2, by omega, m + 1⟩) (sitePos ω ⟨n, false, 0, by omega, m⟩) = b2U :=
    sitePos_U_b2 ω n 0 (by omega) m
  have hp_b : vsub (sitePos ω ⟨n, false, 2, by omega, m + 1⟩) (sitePos ω ⟨n, false, 1, by omega, m + 1⟩) = b1U :=
    sitePos_U_b1 ω n 1 (by omega) (m + 1)
  have hp_c : vsub (sitePos ω ⟨n, false, 1, by omega, m + 1⟩) (sitePos ω ⟨n, false, 0, by omega, m + 1⟩) = b1U :=
    sitePos_U_b1 ω n 0 (by omega) (m + 1)
  have hδa : |dot b2U da| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_a
    have h1 := edgeStretch_le_cellStretch hf hm_a
    unfold edgeStretch at h0 h1; rw [hp_a] at h0 h1
    rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hδb : |dot b1U db| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_b
    have h1 := edgeStretch_le_cellStretch hf hm_b
    unfold edgeStretch at h0 h1; rw [hp_b] at h0 h1
    rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hδc : |dot b1U dc| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_c
    have h1 := edgeStretch_le_cellStretch hf hm_c
    unfold edgeStretch at h0 h1; rw [hp_c] at h0 h1
    rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hθ_step := (U_slab_full_bounds hf n m).1
  have hθa : |dot (rot90 b2U) da - θ| ≤ 500 * Δ := by
    have h := (U_slab_col_bounds hf n m).1 0 (by omega)
    unfold rotB2U edgeRot at h; rw [hp_a] at h; linarith
  have hθb : |dot (rot90 b1U) db - θ| ≤ 500 * Δ := by
    have h1 := (U_slab_col_bounds hf n (m + 1)).2.1 1 (by omega)
    dsimp only at h1 hθ_step
    have h12 : m + 1 + 1 = m + 2 := by omega
    rw [h12] at h1
    have hr : rotB1U ω v n 1 (by omega) (m + 1) = dot (rot90 b1U) db := by
      unfold rotB1U edgeRot; rw [hp_b]
    rw [hr] at h1
    have htri := abs_sub_le (dot (rot90 b1U) db) (θU ω v n (m + 1)) θ
    linarith
  have hθc : |dot (rot90 b1U) dc - θ| ≤ 500 * Δ := by
    have h1 : dot (rot90 b1U) dc = θU ω v n (m + 1) := by
      unfold θU rotB1U edgeRot; rw [hp_c]
    rw [h1]; linarith
  have hea := edge_dev_bound normSq_b2U hδa hθa
  have heb := edge_dev_bound normSq_b1U hδb hθb
  have hec := edge_dev_bound normSq_b1U hδc hθc
  -- Combine: `dv = da - db - dc`, and `rot90(b2U) - rot90(b1U) - rot90(b1U) = (0, L)`
  have hrot_id : (vsub (rot90 b2U) (vadd (rot90 b1U) (rot90 b1U))) = (0, L) := by
    have h := b2U_sub_two_b1U
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [vsub, vadd, rot90] at h1 h2 ⊢
    ext <;> dsimp <;> linarith
  have hdv1 : (vsub (v ⟨n, false, 0, by omega, m + 1⟩) (v ⟨n, false, 0, by omega, m⟩)).1 =
      (vsub da (vsmul θ (rot90 b2U))).1 - (vsub db (vsmul θ (rot90 b1U))).1 -
      (vsub dc (vsmul θ (rot90 b1U))).1 := by
    have hr1 := congrArg (θ * ·) (congrArg Prod.fst hrot_id)
    simp only [da, db, dc, vsub, vadd, vsmul, rot90] at hr1 ⊢; linarith
  have hdv2 : (vsub (v ⟨n, false, 0, by omega, m + 1⟩) (v ⟨n, false, 0, by omega, m⟩)).2 - L * θ =
      (vsub da (vsmul θ (rot90 b2U))).2 - (vsub db (vsmul θ (rot90 b1U))).2 -
      (vsub dc (vsmul θ (rot90 b1U))).2 := by
    have hr2 := congrArg (θ * ·) (congrArg Prod.snd hrot_id)
    simp only [da, db, dc, vsub, vadd, vsmul, rot90] at hr2 ⊢; linarith
  constructor
  · rw [hdv1]
    have t1 := abs_sub ((vsub da (vsmul θ (rot90 b2U))).1 - (vsub db (vsmul θ (rot90 b1U))).1)
      (vsub dc (vsmul θ (rot90 b1U))).1
    have t2 := abs_sub (vsub da (vsmul θ (rot90 b2U))).1 (vsub db (vsmul θ (rot90 b1U))).1
    linarith [hea.1, heb.1, hec.1]
  · rw [hdv2]
    have t1 := abs_sub ((vsub da (vsmul θ (rot90 b2U))).2 - (vsub db (vsmul θ (rot90 b1U))).2)
      (vsub dc (vsmul θ (rot90 b1U))).2
    have t2 := abs_sub (vsub da (vsmul θ (rot90 b2U))).2 (vsub db (vsmul θ (rot90 b1U))).2
    linarith [hea.2, heb.2, hec.2]

/-- Horizontal period step in a `U`-slab at layer `1` (`U(n, 1, m) → U(n, 1, m+1)`). -/
lemma U_horiz_step_layer1 {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let h1 : 1 < blockH (ω n) := by have := blockH_ge_six (ω n); omega
    let dv := vsub (v ⟨n, false, 1, h1, m + 1⟩) (v ⟨n, false, 1, h1, m⟩)
    let Δ := cellStretch ω v n false m + cellStretch ω v n false (m + 1) + cellStretch ω v n false (m + 2)
    |dv.1| ≤ 3000 * Δ ∧ |dv.2 - L * θU ω v n m| ≤ 3000 * Δ := by
  dsimp only
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  have hH6 := blockH_ge_six (ω n)
  set Δ := cellStretch ω v n false m + cellStretch ω v n false (m + 1) + cellStretch ω v n false (m + 2)
  have hs0 := cellStretch_nonneg hf n false m
  have hs1 := cellStretch_nonneg hf n false (m + 1)
  have hs2 := cellStretch_nonneg hf n false (m + 2)
  set θ := θU ω v n m
  -- 3-edge path: `U(1,m) <-b1U- U(0,m) -b2U-> U(2,m+1) <-b1U- U(1,m+1)`
  set da := vsub (v ⟨n, false, 2, by omega, m + 1⟩) (v ⟨n, false, 0, by omega, m⟩)
  set db := vsub (v ⟨n, false, 2, by omega, m + 1⟩) (v ⟨n, false, 1, by omega, m + 1⟩)
  set dc := vsub (v ⟨n, false, 1, by omega, m⟩) (v ⟨n, false, 0, by omega, m⟩)
  have hm_a : (⟨n, false, 2, by omega, m + 1⟩, wInt (ω n) 0 2) ∈
      upContacts ω ⟨n, false, 0, by omega, m⟩ := by unfold upContacts; simp [show 0 + 2 < blockH (ω n) by omega]
  have hm_b : (⟨n, false, 2, by omega, m + 1⟩, wInt (ω n) 1 1) ∈
      upContacts ω ⟨n, false, 1, by omega, m + 1⟩ := by unfold upContacts; simp [show 1 + 1 < blockH (ω n) by omega]
  have hm_c : (⟨n, false, 1, by omega, m⟩, wInt (ω n) 0 1) ∈
      upContacts ω ⟨n, false, 0, by omega, m⟩ := by unfold upContacts; simp [show 0 + 1 < blockH (ω n) by omega]
  have hp_a : vsub (sitePos ω ⟨n, false, 2, by omega, m + 1⟩) (sitePos ω ⟨n, false, 0, by omega, m⟩) = b2U :=
    sitePos_U_b2 ω n 0 (by omega) m
  have hp_b : vsub (sitePos ω ⟨n, false, 2, by omega, m + 1⟩) (sitePos ω ⟨n, false, 1, by omega, m + 1⟩) = b1U :=
    sitePos_U_b1 ω n 1 (by omega) (m + 1)
  have hp_c : vsub (sitePos ω ⟨n, false, 1, by omega, m⟩) (sitePos ω ⟨n, false, 0, by omega, m⟩) = b1U :=
    sitePos_U_b1 ω n 0 (by omega) m
  have hδa : |dot b2U da| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_a; have h1 := edgeStretch_le_cellStretch hf hm_a
    unfold edgeStretch at h0 h1; rw [hp_a] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hδb : |dot b1U db| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_b; have h1 := edgeStretch_le_cellStretch hf hm_b
    unfold edgeStretch at h0 h1; rw [hp_b] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hδc : |dot b1U dc| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_c; have h1 := edgeStretch_le_cellStretch hf hm_c
    unfold edgeStretch at h0 h1; rw [hp_c] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hθ_step := (U_slab_full_bounds hf n m).1
  have hθa : |dot (rot90 b2U) da - θ| ≤ 500 * Δ := by
    have h := (U_slab_col_bounds hf n m).1 0 (by omega)
    unfold rotB2U edgeRot at h; rw [hp_a] at h; linarith
  have hθb : |dot (rot90 b1U) db - θ| ≤ 500 * Δ := by
    have h1 := (U_slab_col_bounds hf n (m + 1)).2.1 1 (by omega)
    dsimp only at h1 hθ_step
    have h12 : m + 1 + 1 = m + 2 := by omega
    rw [h12] at h1
    have hr : rotB1U ω v n 1 (by omega) (m + 1) = dot (rot90 b1U) db := by
      unfold rotB1U edgeRot; rw [hp_b]
    rw [hr] at h1
    have htri := abs_sub_le (dot (rot90 b1U) db) (θU ω v n (m + 1)) θ; linarith
  have hθc : |dot (rot90 b1U) dc - θ| ≤ 500 * Δ := by
    have h1 : dot (rot90 b1U) dc = θ := by unfold θ θU rotB1U edgeRot; rw [hp_c]
    rw [h1, sub_self, abs_zero]; linarith
  have hea := edge_dev_bound normSq_b2U hδa hθa
  have heb := edge_dev_bound normSq_b1U hδb hθb
  have hec := edge_dev_bound normSq_b1U hδc hθc
  have hrot_id : (vsub (rot90 b2U) (vadd (rot90 b1U) (rot90 b1U))) = (0, L) := by
    have h := b2U_sub_two_b1U
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [vsub, vadd, rot90] at h1 h2 ⊢; ext <;> dsimp <;> linarith
  have hdv1 : (vsub (v ⟨n, false, 1, by omega, m + 1⟩) (v ⟨n, false, 1, by omega, m⟩)).1 =
      (vsub da (vsmul θ (rot90 b2U))).1 - (vsub db (vsmul θ (rot90 b1U))).1 -
      (vsub dc (vsmul θ (rot90 b1U))).1 := by
    have hr1 := congrArg (θ * ·) (congrArg Prod.fst hrot_id)
    simp only [da, db, dc, vsub, vadd, vsmul, rot90] at hr1 ⊢; linarith
  have hdv2 : (vsub (v ⟨n, false, 1, by omega, m + 1⟩) (v ⟨n, false, 1, by omega, m⟩)).2 - L * θ =
      (vsub da (vsmul θ (rot90 b2U))).2 - (vsub db (vsmul θ (rot90 b1U))).2 -
      (vsub dc (vsmul θ (rot90 b1U))).2 := by
    have hr2 := congrArg (θ * ·) (congrArg Prod.snd hrot_id)
    simp only [da, db, dc, vsub, vadd, vsmul, rot90] at hr2 ⊢; linarith
  constructor
  · rw [hdv1]
    have t1 := abs_sub ((vsub da (vsmul θ (rot90 b2U))).1 - (vsub db (vsmul θ (rot90 b1U))).1)
      (vsub dc (vsmul θ (rot90 b1U))).1
    have t2 := abs_sub (vsub da (vsmul θ (rot90 b2U))).1 (vsub db (vsmul θ (rot90 b1U))).1
    linarith [hea.1, heb.1, hec.1]
  · rw [hdv2]
    have t1 := abs_sub ((vsub da (vsmul θ (rot90 b2U))).2 - (vsub db (vsmul θ (rot90 b1U))).2)
      (vsub dc (vsmul θ (rot90 b1U))).2
    have t2 := abs_sub (vsub da (vsmul θ (rot90 b2U))).2 (vsub db (vsmul θ (rot90 b1U))).2
    linarith [hea.2, heb.2, hec.2]

/-- Horizontal period step in a `U`-slab at top layer `H - 1` (`U(n, H-1, m) → U(n, H-1, m+1)`). -/
lemma U_horiz_step_top {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let htop : blockH (ω n) - 1 < blockH (ω n) := by have := blockH_ge_six (ω n); omega
    let dv := vsub (v ⟨n, false, blockH (ω n) - 1, htop, m + 1⟩) (v ⟨n, false, blockH (ω n) - 1, htop, m⟩)
    let Δ := cellStretch ω v n false (m - 1) + cellStretch ω v n false m + cellStretch ω v n false (m + 1)
    |dv.1| ≤ 3000 * Δ ∧ |dv.2 - L * θU ω v n m| ≤ 3000 * Δ := by
  dsimp only
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  have hH6 := blockH_ge_six (ω n)
  set H := blockH (ω n)
  set Δ := cellStretch ω v n false (m - 1) + cellStretch ω v n false m + cellStretch ω v n false (m + 1)
  have hs_1 := cellStretch_nonneg hf n false (m - 1)
  have hs0 := cellStretch_nonneg hf n false m
  have hs1 := cellStretch_nonneg hf n false (m + 1)
  set θ := θU ω v n m
  -- 3-edge path: `U(H-1,m) <-b1U- U(H-2,m) <-b1U- U(H-3,m) -b2U-> U(H-1,m+1)`
  set da := vsub (v ⟨n, false, H - 1, by omega, m + 1⟩) (v ⟨n, false, H - 3, by omega, m⟩)
  set db := vsub (v ⟨n, false, H - 1, by omega, m⟩) (v ⟨n, false, H - 2, by omega, m⟩)
  set dc := vsub (v ⟨n, false, H - 2, by omega, m⟩) (v ⟨n, false, H - 3, by omega, m⟩)
  have hm_a : (⟨n, false, H - 1, by omega, m + 1⟩, wInt (ω n) (H - 3) 2) ∈
      upContacts ω ⟨n, false, H - 3, by omega, m⟩ := by
    unfold upContacts; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
    left; left; left; right
    have hk : H - 3 + 2 < H := by omega
    rw [dif_pos hk]; simp only [List.mem_singleton, Prod.mk.injEq, and_true]; exact site_eq rfl rfl (by omega) rfl
  have hm_b : (⟨n, false, H - 1, by omega, m⟩, wInt (ω n) (H - 2) 1) ∈
      upContacts ω ⟨n, false, H - 2, by omega, m⟩ := by
    unfold upContacts; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
    left; left; left; left
    have hk : H - 2 + 1 < H := by omega
    rw [dif_pos hk]; simp only [List.mem_singleton, Prod.mk.injEq, and_true]; exact site_eq rfl rfl (by omega) rfl
  have hm_c : (⟨n, false, H - 2, by omega, m⟩, wInt (ω n) (H - 3) 1) ∈
      upContacts ω ⟨n, false, H - 3, by omega, m⟩ := by
    unfold upContacts; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
    left; left; left; left
    have hk : H - 3 + 1 < H := by omega
    rw [dif_pos hk]; simp only [List.mem_singleton, Prod.mk.injEq, and_true]; exact site_eq rfl rfl (by omega) rfl
  have hp_a : vsub (sitePos ω ⟨n, false, H - 1, by omega, m + 1⟩) (sitePos ω ⟨n, false, H - 3, by omega, m⟩) = b2U := by
    have hsite : (⟨n, false, H - 3 + 2, by omega, m + 1⟩ : Site ω) = ⟨n, false, H - 1, by omega, m + 1⟩ := site_eq rfl rfl (by omega) rfl
    rw [← hsite]; exact sitePos_U_b2 ω n (H - 3) (by omega) m
  have hp_b : vsub (sitePos ω ⟨n, false, H - 1, by omega, m⟩) (sitePos ω ⟨n, false, H - 2, by omega, m⟩) = b1U := by
    have hsite : (⟨n, false, H - 2 + 1, by omega, m⟩ : Site ω) = ⟨n, false, H - 1, by omega, m⟩ := site_eq rfl rfl (by omega) rfl
    rw [← hsite]; exact sitePos_U_b1 ω n (H - 2) (by omega) m
  have hp_c : vsub (sitePos ω ⟨n, false, H - 2, by omega, m⟩) (sitePos ω ⟨n, false, H - 3, by omega, m⟩) = b1U := by
    have hsite : (⟨n, false, H - 3 + 1, by omega, m⟩ : Site ω) = ⟨n, false, H - 2, by omega, m⟩ := site_eq rfl rfl (by omega) rfl
    rw [← hsite]; exact sitePos_U_b1 ω n (H - 3) (by omega) m
  have hδa : |dot b2U da| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_a; have h1 := edgeStretch_le_cellStretch hf hm_a
    unfold edgeStretch at h0 h1; rw [hp_a] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hδb : |dot b1U db| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_b; have h1 := edgeStretch_le_cellStretch hf hm_b
    unfold edgeStretch at h0 h1; rw [hp_b] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hδc : |dot b1U dc| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_c; have h1 := edgeStretch_le_cellStretch hf hm_c
    unfold edgeStretch at h0 h1; rw [hp_c] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hθa : |dot (rot90 b2U) da - θ| ≤ 500 * Δ := by
    have h := (U_slab_col_bounds hf n m).1 (H - 3) (by omega)
    have hrot : rotB2U ω v n (H - 3) (by omega) m = dot (rot90 b2U) da := by
      unfold rotB2U edgeRot
      have hsite : (⟨n, false, H - 3 + 2, by omega, m + 1⟩ : Site ω) = ⟨n, false, H - 1, by omega, m + 1⟩ := by
        exact site_eq rfl rfl (by omega) rfl
      rw [hsite, hp_a]
    rw [hrot] at h; linarith
  have hθb : |dot (rot90 b1U) db - θ| ≤ 500 * Δ := by
    have h := (U_slab_full_bounds hf n m).2 (H - 2) (by omega)
    have hrot : rotB1U ω v n (H - 2) (by omega) m = dot (rot90 b1U) db := by
      unfold rotB1U edgeRot
      have hsite : (⟨n, false, H - 2 + 1, by omega, m⟩ : Site ω) = ⟨n, false, H - 1, by omega, m⟩ := by
        exact site_eq rfl rfl (by omega) rfl
      rw [hsite, hp_b]
    rw [hrot] at h; linarith
  have hθc : |dot (rot90 b1U) dc - θ| ≤ 500 * Δ := by
    have h := (U_slab_full_bounds hf n m).2 (H - 3) (by omega)
    have hrot : rotB1U ω v n (H - 3) (by omega) m = dot (rot90 b1U) dc := by
      unfold rotB1U edgeRot
      have hsite : (⟨n, false, H - 3 + 1, by omega, m⟩ : Site ω) = ⟨n, false, H - 2, by omega, m⟩ := by
        exact site_eq rfl rfl (by omega) rfl
      rw [hsite, hp_c]
    rw [hrot] at h; linarith
  have hea := edge_dev_bound normSq_b2U hδa hθa
  have heb := edge_dev_bound normSq_b1U hδb hθb
  have hec := edge_dev_bound normSq_b1U hδc hθc
  have hrot_id : (vsub (rot90 b2U) (vadd (rot90 b1U) (rot90 b1U))) = (0, L) := by
    have h := b2U_sub_two_b1U
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [vsub, vadd, rot90] at h1 h2 ⊢; ext <;> dsimp <;> linarith
  have hdv1 : (vsub (v ⟨n, false, H - 1, by omega, m + 1⟩) (v ⟨n, false, H - 1, by omega, m⟩)).1 =
      (vsub da (vsmul θ (rot90 b2U))).1 - (vsub db (vsmul θ (rot90 b1U))).1 -
      (vsub dc (vsmul θ (rot90 b1U))).1 := by
    have hr1 := congrArg (θ * ·) (congrArg Prod.fst hrot_id)
    simp only [da, db, dc, vsub, vadd, vsmul, rot90] at hr1 ⊢; linarith
  have hdv2 : (vsub (v ⟨n, false, H - 1, by omega, m + 1⟩) (v ⟨n, false, H - 1, by omega, m⟩)).2 - L * θ =
      (vsub da (vsmul θ (rot90 b2U))).2 - (vsub db (vsmul θ (rot90 b1U))).2 -
      (vsub dc (vsmul θ (rot90 b1U))).2 := by
    have hr2 := congrArg (θ * ·) (congrArg Prod.snd hrot_id)
    simp only [da, db, dc, vsub, vadd, vsmul, rot90] at hr2 ⊢; linarith
  constructor
  · rw [hdv1]
    have t1 := abs_sub ((vsub da (vsmul θ (rot90 b2U))).1 - (vsub db (vsmul θ (rot90 b1U))).1)
      (vsub dc (vsmul θ (rot90 b1U))).1
    have t2 := abs_sub (vsub da (vsmul θ (rot90 b2U))).1 (vsub db (vsmul θ (rot90 b1U))).1
    linarith [hea.1, heb.1, hec.1]
  · rw [hdv2]
    have t1 := abs_sub ((vsub da (vsmul θ (rot90 b2U))).2 - (vsub db (vsmul θ (rot90 b1U))).2)
      (vsub dc (vsmul θ (rot90 b1U))).2
    have t2 := abs_sub (vsub da (vsmul θ (rot90 b2U))).2 (vsub db (vsmul θ (rot90 b1U))).2
    linarith [hea.2, heb.2, hec.2]

/-- Horizontal period step in a `D`-slab at layer `0` (`D(n, 0, m-1) → D(n, 0, m)`). -/
lemma D_horiz_step_layer0 {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let h0 : 0 < blockH (ω n) := by have := blockH_ge_six (ω n); omega
    let dv := vsub (v ⟨n, true, 0, h0, m⟩) (v ⟨n, true, 0, h0, m - 1⟩)
    let Δ := cellStretch ω v n true (m - 2) + cellStretch ω v n true (m - 1) + cellStretch ω v n true m
    |dv.1| ≤ 3000 * Δ ∧ |dv.2 - L * θD ω v n m| ≤ 3000 * Δ := by
  dsimp only
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  have hH6 := blockH_ge_six (ω n)
  set Δ := cellStretch ω v n true (m - 2) + cellStretch ω v n true (m - 1) + cellStretch ω v n true m
  have hs_2 := cellStretch_nonneg hf n true (m - 2)
  have hs_1 := cellStretch_nonneg hf n true (m - 1)
  have hs0 := cellStretch_nonneg hf n true m
  set θ := θD ω v n m
  -- 3-edge path: `D(0,m-1) -b1D-> D(1,m-1) -b1D-> D(2,m-1) <-b2D- D(0,m)`
  set da := vsub (v ⟨n, true, 1, by omega, m - 1⟩) (v ⟨n, true, 0, by omega, m - 1⟩)
  set db := vsub (v ⟨n, true, 2, by omega, m - 1⟩) (v ⟨n, true, 1, by omega, m - 1⟩)
  set dc := vsub (v ⟨n, true, 2, by omega, m - 1⟩) (v ⟨n, true, 0, by omega, m⟩)
  have hm_a : (⟨n, true, 1, by omega, m - 1⟩, wInt (ω n) 0 1) ∈
      upContacts ω ⟨n, true, 0, by omega, m - 1⟩ := by unfold upContacts; simp [show 0 + 1 < blockH (ω n) by omega]
  have hm_b : (⟨n, true, 2, by omega, m - 1⟩, wInt (ω n) 1 1) ∈
      upContacts ω ⟨n, true, 1, by omega, m - 1⟩ := by unfold upContacts; simp [show 1 + 1 < blockH (ω n) by omega]
  have hm_c : (⟨n, true, 2, by omega, m - 1⟩, wInt (ω n) 0 2) ∈
      upContacts ω ⟨n, true, 0, by omega, m⟩ := by unfold upContacts; simp [show 0 + 2 < blockH (ω n) by omega]
  have hp_a : vsub (sitePos ω ⟨n, true, 1, by omega, m - 1⟩) (sitePos ω ⟨n, true, 0, by omega, m - 1⟩) = b1D :=
    sitePos_D_b1 ω n 0 (by omega) (m - 1)
  have hp_b : vsub (sitePos ω ⟨n, true, 2, by omega, m - 1⟩) (sitePos ω ⟨n, true, 1, by omega, m - 1⟩) = b1D :=
    sitePos_D_b1 ω n 1 (by omega) (m - 1)
  have hp_c : vsub (sitePos ω ⟨n, true, 2, by omega, m - 1⟩) (sitePos ω ⟨n, true, 0, by omega, m⟩) = b2D :=
    sitePos_D_b2 ω n 0 (by omega) m
  have hδa : |dot b1D da| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_a; have h1 := edgeStretch_le_cellStretch hf hm_a
    unfold edgeStretch at h0 h1; rw [hp_a] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hδb : |dot b1D db| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_b; have h1 := edgeStretch_le_cellStretch hf hm_b
    unfold edgeStretch at h0 h1; rw [hp_b] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hδc : |dot b2D dc| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_c; have h1 := edgeStretch_le_cellStretch hf hm_c
    unfold edgeStretch at h0 h1; rw [hp_c] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hθ_step := (D_slab_full_bounds hf n m).1
  have hθa : |dot (rot90 b1D) da - θ| ≤ 500 * Δ := by
    have h1 : dot (rot90 b1D) da = θD ω v n (m - 1) := by unfold θD rotB1D edgeRot; rw [hp_a]
    rw [h1]; linarith
  have hθb : |dot (rot90 b1D) db - θ| ≤ 500 * Δ := by
    have h1 := (D_slab_col_bounds hf n (m - 1)).2.1 1 (by omega)
    dsimp only at h1 hθ_step
    have h2 : (m - 1) - 1 = m - 2 := by omega
    rw [h2] at h1
    have hr : rotB1D ω v n 1 (by omega) (m - 1) = dot (rot90 b1D) db := by
      unfold rotB1D edgeRot; rw [hp_b]
    rw [hr] at h1
    have htri := abs_sub_le (dot (rot90 b1D) db) (θD ω v n (m - 1)) θ; linarith
  have hθc : |dot (rot90 b2D) dc - θ| ≤ 500 * Δ := by
    have h := (D_slab_col_bounds hf n m).1 0 (by omega)
    unfold rotB2D edgeRot at h; rw [hp_c] at h; linarith
  have hea := edge_dev_bound normSq_b1D hδa hθa
  have heb := edge_dev_bound normSq_b1D hδb hθb
  have hec := edge_dev_bound normSq_b2D hδc hθc
  have hrot_id : (vsub (vadd (rot90 b1D) (rot90 b1D)) (rot90 b2D)) = (0, L) := by
    have h := two_b1D_sub_b2D
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [vsub, vadd, rot90] at h1 h2 ⊢; ext <;> dsimp <;> linarith
  have hdv1 : (vsub (v ⟨n, true, 0, by omega, m⟩) (v ⟨n, true, 0, by omega, m - 1⟩)).1 =
      (vsub da (vsmul θ (rot90 b1D))).1 + (vsub db (vsmul θ (rot90 b1D))).1 -
      (vsub dc (vsmul θ (rot90 b2D))).1 := by
    have hr1 := congrArg (θ * ·) (congrArg Prod.fst hrot_id)
    simp only [da, db, dc, vsub, vadd, vsmul, rot90] at hr1 ⊢; linarith
  have hdv2 : (vsub (v ⟨n, true, 0, by omega, m⟩) (v ⟨n, true, 0, by omega, m - 1⟩)).2 - L * θ =
      (vsub da (vsmul θ (rot90 b1D))).2 + (vsub db (vsmul θ (rot90 b1D))).2 -
      (vsub dc (vsmul θ (rot90 b2D))).2 := by
    have hr2 := congrArg (θ * ·) (congrArg Prod.snd hrot_id)
    simp only [da, db, dc, vsub, vadd, vsmul, rot90] at hr2 ⊢; linarith
  constructor
  · rw [hdv1]
    have t1 := abs_sub ((vsub da (vsmul θ (rot90 b1D))).1 + (vsub db (vsmul θ (rot90 b1D))).1)
      (vsub dc (vsmul θ (rot90 b2D))).1
    have t2 := abs_add_le (vsub da (vsmul θ (rot90 b1D))).1 (vsub db (vsmul θ (rot90 b1D))).1
    linarith [hea.1, heb.1, hec.1]
  · rw [hdv2]
    have t1 := abs_sub ((vsub da (vsmul θ (rot90 b1D))).2 + (vsub db (vsmul θ (rot90 b1D))).2)
      (vsub dc (vsmul θ (rot90 b2D))).2
    have t2 := abs_add_le (vsub da (vsmul θ (rot90 b1D))).2 (vsub db (vsmul θ (rot90 b1D))).2
    linarith [hea.2, heb.2, hec.2]

/-- Horizontal period step in a `D`-slab at layer `1` (`D(n, 1, m-1) → D(n, 1, m)`). -/
lemma D_horiz_step_layer1 {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let h1 : 1 < blockH (ω n) := by have := blockH_ge_six (ω n); omega
    let dv := vsub (v ⟨n, true, 1, h1, m⟩) (v ⟨n, true, 1, h1, m - 1⟩)
    let Δ := cellStretch ω v n true (m - 2) + cellStretch ω v n true (m - 1) + cellStretch ω v n true m
    |dv.1| ≤ 3000 * Δ ∧ |dv.2 - L * θD ω v n m| ≤ 3000 * Δ := by
  dsimp only
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  have hH6 := blockH_ge_six (ω n)
  set Δ := cellStretch ω v n true (m - 2) + cellStretch ω v n true (m - 1) + cellStretch ω v n true m
  have hs_2 := cellStretch_nonneg hf n true (m - 2)
  have hs_1 := cellStretch_nonneg hf n true (m - 1)
  have hs0 := cellStretch_nonneg hf n true m
  set θ := θD ω v n m
  -- 3-edge path: `D(1,m-1) -b1D-> D(2,m-1) <-b2D- D(0,m) -b1D-> D(1,m)`
  set da := vsub (v ⟨n, true, 1, by omega, m⟩) (v ⟨n, true, 0, by omega, m⟩)
  set db := vsub (v ⟨n, true, 2, by omega, m - 1⟩) (v ⟨n, true, 1, by omega, m - 1⟩)
  set dc := vsub (v ⟨n, true, 2, by omega, m - 1⟩) (v ⟨n, true, 0, by omega, m⟩)
  have hm_a : (⟨n, true, 1, by omega, m⟩, wInt (ω n) 0 1) ∈
      upContacts ω ⟨n, true, 0, by omega, m⟩ := by unfold upContacts; simp [show 0 + 1 < blockH (ω n) by omega]
  have hm_b : (⟨n, true, 2, by omega, m - 1⟩, wInt (ω n) 1 1) ∈
      upContacts ω ⟨n, true, 1, by omega, m - 1⟩ := by unfold upContacts; simp [show 1 + 1 < blockH (ω n) by omega]
  have hm_c : (⟨n, true, 2, by omega, m - 1⟩, wInt (ω n) 0 2) ∈
      upContacts ω ⟨n, true, 0, by omega, m⟩ := by unfold upContacts; simp [show 0 + 2 < blockH (ω n) by omega]
  have hp_a : vsub (sitePos ω ⟨n, true, 1, by omega, m⟩) (sitePos ω ⟨n, true, 0, by omega, m⟩) = b1D :=
    sitePos_D_b1 ω n 0 (by omega) m
  have hp_b : vsub (sitePos ω ⟨n, true, 2, by omega, m - 1⟩) (sitePos ω ⟨n, true, 1, by omega, m - 1⟩) = b1D :=
    sitePos_D_b1 ω n 1 (by omega) (m - 1)
  have hp_c : vsub (sitePos ω ⟨n, true, 2, by omega, m - 1⟩) (sitePos ω ⟨n, true, 0, by omega, m⟩) = b2D :=
    sitePos_D_b2 ω n 0 (by omega) m
  have hδa : |dot b1D da| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_a; have h1 := edgeStretch_le_cellStretch hf hm_a
    unfold edgeStretch at h0 h1; rw [hp_a] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hδb : |dot b1D db| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_b; have h1 := edgeStretch_le_cellStretch hf hm_b
    unfold edgeStretch at h0 h1; rw [hp_b] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hδc : |dot b2D dc| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_c; have h1 := edgeStretch_le_cellStretch hf hm_c
    unfold edgeStretch at h0 h1; rw [hp_c] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hθ_step := (D_slab_full_bounds hf n m).1
  have hθa : |dot (rot90 b1D) da - θ| ≤ 500 * Δ := by
    have h1 : dot (rot90 b1D) da = θ := by unfold θ θD rotB1D edgeRot; rw [hp_a]
    rw [h1, sub_self, abs_zero]; linarith
  have hθb : |dot (rot90 b1D) db - θ| ≤ 500 * Δ := by
    have h1 := (D_slab_col_bounds hf n (m - 1)).2.1 1 (by omega)
    dsimp only at h1 hθ_step
    have h2 : (m - 1) - 1 = m - 2 := by omega
    rw [h2] at h1
    have hr : rotB1D ω v n 1 (by omega) (m - 1) = dot (rot90 b1D) db := by
      unfold rotB1D edgeRot; rw [hp_b]
    rw [hr] at h1
    have htri := abs_sub_le (dot (rot90 b1D) db) (θD ω v n (m - 1)) θ; linarith
  have hθc : |dot (rot90 b2D) dc - θ| ≤ 500 * Δ := by
    have h := (D_slab_col_bounds hf n m).1 0 (by omega)
    unfold rotB2D edgeRot at h; rw [hp_c] at h; linarith
  have hea := edge_dev_bound normSq_b1D hδa hθa
  have heb := edge_dev_bound normSq_b1D hδb hθb
  have hec := edge_dev_bound normSq_b2D hδc hθc
  have hrot_id : (vsub (vadd (rot90 b1D) (rot90 b1D)) (rot90 b2D)) = (0, L) := by
    have h := two_b1D_sub_b2D
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [vsub, vadd, rot90] at h1 h2 ⊢; ext <;> dsimp <;> linarith
  have hdv1 : (vsub (v ⟨n, true, 1, by omega, m⟩) (v ⟨n, true, 1, by omega, m - 1⟩)).1 =
      (vsub da (vsmul θ (rot90 b1D))).1 + (vsub db (vsmul θ (rot90 b1D))).1 -
      (vsub dc (vsmul θ (rot90 b2D))).1 := by
    have hr1 := congrArg (θ * ·) (congrArg Prod.fst hrot_id)
    simp only [da, db, dc, vsub, vadd, vsmul, rot90] at hr1 ⊢; linarith
  have hdv2 : (vsub (v ⟨n, true, 1, by omega, m⟩) (v ⟨n, true, 1, by omega, m - 1⟩)).2 - L * θ =
      (vsub da (vsmul θ (rot90 b1D))).2 + (vsub db (vsmul θ (rot90 b1D))).2 -
      (vsub dc (vsmul θ (rot90 b2D))).2 := by
    have hr2 := congrArg (θ * ·) (congrArg Prod.snd hrot_id)
    simp only [da, db, dc, vsub, vadd, vsmul, rot90] at hr2 ⊢; linarith
  constructor
  · rw [hdv1]
    have t1 := abs_sub ((vsub da (vsmul θ (rot90 b1D))).1 + (vsub db (vsmul θ (rot90 b1D))).1)
      (vsub dc (vsmul θ (rot90 b2D))).1
    have t2 := abs_add_le (vsub da (vsmul θ (rot90 b1D))).1 (vsub db (vsmul θ (rot90 b1D))).1
    linarith [hea.1, heb.1, hec.1]
  · rw [hdv2]
    have t1 := abs_sub ((vsub da (vsmul θ (rot90 b1D))).2 + (vsub db (vsmul θ (rot90 b1D))).2)
      (vsub dc (vsmul θ (rot90 b2D))).2
    have t2 := abs_add_le (vsub da (vsmul θ (rot90 b1D))).2 (vsub db (vsmul θ (rot90 b1D))).2
    linarith [hea.2, heb.2, hec.2]

/-- Horizontal period step in a `D`-slab at top layer `H - 1` (`D(n, H-1, m-1) → D(n, H-1, m)`). -/
lemma D_horiz_step_top {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let htop : blockH (ω n) - 1 < blockH (ω n) := by have := blockH_ge_six (ω n); omega
    let dv := vsub (v ⟨n, true, blockH (ω n) - 1, htop, m⟩) (v ⟨n, true, blockH (ω n) - 1, htop, m - 1⟩)
    let Δ := cellStretch ω v n true (m - 1) + cellStretch ω v n true m + cellStretch ω v n true (m + 1)
    |dv.1| ≤ 3000 * Δ ∧ |dv.2 - L * θD ω v n m| ≤ 3000 * Δ := by
  dsimp only
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  have hH6 := blockH_ge_six (ω n)
  set H := blockH (ω n)
  set Δ := cellStretch ω v n true (m - 1) + cellStretch ω v n true m + cellStretch ω v n true (m + 1)
  have hs_1 := cellStretch_nonneg hf n true (m - 1)
  have hs0 := cellStretch_nonneg hf n true m
  have hs1 := cellStretch_nonneg hf n true (m + 1)
  set θ := θD ω v n m
  -- 3-edge path: `D(H-1,m-1) <-b2D- D(H-3,m) -b1D-> D(H-2,m) -b1D-> D(H-1,m)`
  set da := vsub (v ⟨n, true, H - 1, by omega, m⟩) (v ⟨n, true, H - 2, by omega, m⟩)
  set db := vsub (v ⟨n, true, H - 2, by omega, m⟩) (v ⟨n, true, H - 3, by omega, m⟩)
  set dc := vsub (v ⟨n, true, H - 1, by omega, m - 1⟩) (v ⟨n, true, H - 3, by omega, m⟩)
  have hm_a : (⟨n, true, H - 1, by omega, m⟩, wInt (ω n) (H - 2) 1) ∈
      upContacts ω ⟨n, true, H - 2, by omega, m⟩ := by
    unfold upContacts; simp only [↓reduceIte, List.mem_append]
    left; left; left; left
    have hk : H - 2 + 1 < H := by omega
    rw [dif_pos hk]; simp only [List.mem_singleton, Prod.mk.injEq, and_true]; exact site_eq rfl rfl (by omega) rfl
  have hm_b : (⟨n, true, H - 2, by omega, m⟩, wInt (ω n) (H - 3) 1) ∈
      upContacts ω ⟨n, true, H - 3, by omega, m⟩ := by
    unfold upContacts; simp only [↓reduceIte, List.mem_append]
    left; left; left; left
    have hk : H - 3 + 1 < H := by omega
    rw [dif_pos hk]; simp only [List.mem_singleton, Prod.mk.injEq, and_true]; exact site_eq rfl rfl (by omega) rfl
  have hm_c : (⟨n, true, H - 1, by omega, m - 1⟩, wInt (ω n) (H - 3) 2) ∈
      upContacts ω ⟨n, true, H - 3, by omega, m⟩ := by
    unfold upContacts; simp only [↓reduceIte, List.mem_append]
    left; left; left; right
    have hk : H - 3 + 2 < H := by omega
    rw [dif_pos hk]; simp only [List.mem_singleton, Prod.mk.injEq, and_true]; exact site_eq rfl rfl (by omega) rfl
  have hp_a : vsub (sitePos ω ⟨n, true, H - 1, by omega, m⟩) (sitePos ω ⟨n, true, H - 2, by omega, m⟩) = b1D := by
    have hsite : (⟨n, true, H - 2 + 1, by omega, m⟩ : Site ω) = ⟨n, true, H - 1, by omega, m⟩ := site_eq rfl rfl (by omega) rfl
    rw [← hsite]; exact sitePos_D_b1 ω n (H - 2) (by omega) m
  have hp_b : vsub (sitePos ω ⟨n, true, H - 2, by omega, m⟩) (sitePos ω ⟨n, true, H - 3, by omega, m⟩) = b1D := by
    have hsite : (⟨n, true, H - 3 + 1, by omega, m⟩ : Site ω) = ⟨n, true, H - 2, by omega, m⟩ := site_eq rfl rfl (by omega) rfl
    rw [← hsite]; exact sitePos_D_b1 ω n (H - 3) (by omega) m
  have hp_c : vsub (sitePos ω ⟨n, true, H - 1, by omega, m - 1⟩) (sitePos ω ⟨n, true, H - 3, by omega, m⟩) = b2D := by
    have hsite : (⟨n, true, H - 3 + 2, by omega, m - 1⟩ : Site ω) = ⟨n, true, H - 1, by omega, m - 1⟩ := site_eq rfl rfl (by omega) rfl
    rw [← hsite]; exact sitePos_D_b2 ω n (H - 3) (by omega) m
  have hδa : |dot b1D da| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_a; have h1 := edgeStretch_le_cellStretch hf hm_a
    unfold edgeStretch at h0 h1; rw [hp_a] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hδb : |dot b1D db| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_b; have h1 := edgeStretch_le_cellStretch hf hm_b
    unfold edgeStretch at h0 h1; rw [hp_b] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hδc : |dot b2D dc| ≤ 500 * Δ := by
    have h0 := edgeStretch_nonneg_of_flex hf hm_c; have h1 := edgeStretch_le_cellStretch hf hm_c
    unfold edgeStretch at h0 h1; rw [hp_c] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1; linarith
  have hθa : |dot (rot90 b1D) da - θ| ≤ 500 * Δ := by
    have h := (D_slab_full_bounds hf n m).2 (H - 2) (by omega)
    have hrot : rotB1D ω v n (H - 2) (by omega) m = dot (rot90 b1D) da := by
      unfold rotB1D edgeRot
      have hsite : (⟨n, true, H - 2 + 1, by omega, m⟩ : Site ω) = ⟨n, true, H - 1, by omega, m⟩ := by
        exact site_eq rfl rfl (by omega) rfl
      rw [hsite, hp_a]
    rw [hrot] at h; linarith
  have hθb : |dot (rot90 b1D) db - θ| ≤ 500 * Δ := by
    have h := (D_slab_full_bounds hf n m).2 (H - 3) (by omega)
    have hrot : rotB1D ω v n (H - 3) (by omega) m = dot (rot90 b1D) db := by
      unfold rotB1D edgeRot
      have hsite : (⟨n, true, H - 3 + 1, by omega, m⟩ : Site ω) = ⟨n, true, H - 2, by omega, m⟩ := by
        exact site_eq rfl rfl (by omega) rfl
      rw [hsite, hp_b]
    rw [hrot] at h; linarith
  have hθc : |dot (rot90 b2D) dc - θ| ≤ 500 * Δ := by
    have h := (D_slab_col_bounds hf n m).1 (H - 3) (by omega)
    have hrot : rotB2D ω v n (H - 3) (by omega) m = dot (rot90 b2D) dc := by
      unfold rotB2D edgeRot
      have hsite : (⟨n, true, H - 3 + 2, by omega, m - 1⟩ : Site ω) = ⟨n, true, H - 1, by omega, m - 1⟩ := by
        exact site_eq rfl rfl (by omega) rfl
      rw [hsite, hp_c]
    rw [hrot] at h; linarith
  have hea := edge_dev_bound normSq_b1D hδa hθa
  have heb := edge_dev_bound normSq_b1D hδb hθb
  have hec := edge_dev_bound normSq_b2D hδc hθc
  have hrot_id : (vsub (vadd (rot90 b1D) (rot90 b1D)) (rot90 b2D)) = (0, L) := by
    have h := two_b1D_sub_b2D
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [vsub, vadd, rot90] at h1 h2 ⊢; ext <;> dsimp <;> linarith
  have hdv1 : (vsub (v ⟨n, true, H - 1, by omega, m⟩) (v ⟨n, true, H - 1, by omega, m - 1⟩)).1 =
      (vsub da (vsmul θ (rot90 b1D))).1 + (vsub db (vsmul θ (rot90 b1D))).1 -
      (vsub dc (vsmul θ (rot90 b2D))).1 := by
    have hr1 := congrArg (θ * ·) (congrArg Prod.fst hrot_id)
    simp only [da, db, dc, vsub, vadd, vsmul, rot90] at hr1 ⊢; linarith
  have hdv2 : (vsub (v ⟨n, true, H - 1, by omega, m⟩) (v ⟨n, true, H - 1, by omega, m - 1⟩)).2 - L * θ =
      (vsub da (vsmul θ (rot90 b1D))).2 + (vsub db (vsmul θ (rot90 b1D))).2 -
      (vsub dc (vsmul θ (rot90 b2D))).2 := by
    have hr2 := congrArg (θ * ·) (congrArg Prod.snd hrot_id)
    simp only [da, db, dc, vsub, vadd, vsmul, rot90] at hr2 ⊢; linarith
  constructor
  · rw [hdv1]
    have t1 := abs_sub ((vsub da (vsmul θ (rot90 b1D))).1 + (vsub db (vsmul θ (rot90 b1D))).1)
      (vsub dc (vsmul θ (rot90 b2D))).1
    have t2 := abs_add_le (vsub da (vsmul θ (rot90 b1D))).1 (vsub db (vsmul θ (rot90 b1D))).1
    linarith [hea.1, heb.1, hec.1]
  · rw [hdv2]
    have t1 := abs_sub ((vsub da (vsmul θ (rot90 b1D))).2 + (vsub db (vsmul θ (rot90 b1D))).2)
      (vsub dc (vsmul θ (rot90 b2D))).2
    have t2 := abs_add_le (vsub da (vsmul θ (rot90 b1D))).2 (vsub db (vsmul θ (rot90 b1D))).2
    linarith [hea.2, heb.2, hec.2]

/-- 2D linear inversion for `α · rot90(cPlus) - β · rot90(cMinus) = w`. -/
private lemma rot90_cPlus_cMinus_bound (α β : ℝ) (w : Vec2)
    (hw : vsub (vsmul α (rot90 cPlus)) (vsmul β (rot90 cMinus)) = w) :
    |α| ≤ 2 * (|w.1| + |w.2|) ∧ |β| ≤ 2 * (|w.1| + |w.2|) := by
  have h1 := congrArg Prod.fst hw
  have h2 := congrArg Prod.snd hw
  unfold vsub vsmul rot90 cPlus cMinus at h1 h2
  dsimp only at h1 h2
  have hs7 := s7_ne_zero
  have hs6 := s6_ne_zero
  have hdiff : α - β = -(s7 / s6) * w.1 := by
    have : -(s6 / s7) * (α - β) = w.1 := by linarith
    field_simp [hs6]
    have hmul : s6 * (α - β) = -(s7 * w.1) := by
      have : (-(s6 / s7) * (α - β)) * s7 = w.1 * s7 := congrArg (· * s7) this
      have hsimp : -(s6 / s7) * (α - β) * s7 = -(s6 * (α - β)) := by field_simp [hs7]
      linarith
    linarith
  have hsum : α + β = s7 * w.2 := by
    have : (1 / s7) * (α + β) = w.2 := by calc (1 / s7) * (α + β) = α * (1 / s7) - β * (-1 / s7) := by ring
      _ = w.2 := h2
    have : (1 / s7) * (α + β) * s7 = w.2 * s7 := congrArg (· * s7) this
    have hsimp : (1 / s7) * (α + β) * s7 = α + β := by field_simp [hs7]
    linarith
  have hα : α = (s7 * w.2 - (s7 / s6) * w.1) / 2 := by linarith
  have hβ : β = (s7 * w.2 + (s7 / s6) * w.1) / 2 := by linarith
  have hs7_le : s7 ≤ 3 := by linarith [s7_bounds.2]
  have hrat_pos : 0 < s7 / s6 := div_pos s7_pos s6_pos
  have hrat_le : s7 / s6 ≤ 2 := by
    rw [div_le_iff₀ s6_pos]; linarith [s7_bounds.2, s6_bounds.1]
  constructor
  · rw [hα]
    have t1 : |(s7 * w.2 - (s7 / s6) * w.1) / 2| = |s7 * w.2 - (s7 / s6) * w.1| / 2 := by
      rw [abs_div]; norm_num
    have t2 := abs_sub (s7 * w.2) ((s7 / s6) * w.1)
    rw [abs_mul, abs_mul, abs_of_pos s7_pos, abs_of_pos hrat_pos] at t2
    nlinarith [abs_nonneg w.1, abs_nonneg w.2]
  · rw [hβ]
    have t1 : |(s7 * w.2 + (s7 / s6) * w.1) / 2| = |s7 * w.2 + (s7 / s6) * w.1| / 2 := by
      rw [abs_div]; norm_num
    have t2 := abs_add_le (s7 * w.2) ((s7 / s6) * w.1)
    rw [abs_mul, abs_mul, abs_of_pos s7_pos, abs_of_pos hrat_pos] at t2
    nlinarith [abs_nonneg w.1, abs_nonneg w.2]

/-- Pure algebraic vector identity for boundary closed-loop error decomposition. -/
private lemma loop_err_id (cp cm e1 e2 e3 w1 w2 d1 d2 d3 : Vec2) (θ : ℝ)
    (hloop : vsub w1 w2 = vsub (vadd d1 d2) d3)
    (hgeom : vsub cp cm = vsub (vadd e1 e2) e3)
    (hcp : w1 = vadd (vsmul (dot cp w1) cp) (vsmul (dot (rot90 cp) w1) (rot90 cp)))
    (hcm : w2 = vadd (vsmul (dot cm w2) cm) (vsmul (dot (rot90 cm) w2) (rot90 cm))) :
    vsub (vsmul (dot (rot90 cp) w1 - θ) (rot90 cp)) (vsmul (dot (rot90 cm) w2 - θ) (rot90 cm)) =
    vsub (vsub (vsub (vadd (vsub d1 (vsmul θ (rot90 e1))) (vsub d2 (vsmul θ (rot90 e2))))
      (vsub d3 (vsmul θ (rot90 e3)))) (vsmul (dot cp w1) cp))
      (vsmul (-dot cm w2) cm) := by
  have hl1 := congrArg Prod.fst hloop; have hl2 := congrArg Prod.snd hloop
  have hg1 := congrArg Prod.fst hgeom; have hg2 := congrArg Prod.snd hgeom
  have hc1 := congrArg Prod.fst hcp; have hc2 := congrArg Prod.snd hcp
  have hm1 := congrArg Prod.fst hcm; have hm2 := congrArg Prod.snd hcm
  simp only [vsub, vadd, vsmul, rot90] at hl1 hl2 hg1 hg2 hc1 hc2 hm1 hm2 ⊢
  ext
  · dsimp; linear_combination hl1 - hc1 + hm1 + θ * hg2
  · dsimp; linear_combination hl2 - hc2 + hm2 - θ * hg1

private lemma cPlus_cMinus_abs_le_one :
    |cPlus.1| ≤ 1 ∧ |cPlus.2| ≤ 1 ∧ |cMinus.1| ≤ 1 ∧ |cMinus.2| ≤ 1 := by
  have h1 := normSq_cPlus; have h2 := normSq_cMinus
  unfold normSq dot at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
    nlinarith only [h1, h2, sq_nonneg cPlus.1, sq_nonneg cPlus.2, sq_nonneg cMinus.1, sq_nonneg cMinus.2]

private lemma errVec_five_bound {e a b c d f : Vec2} {A B C D F M : ℝ}
    (he : e = vsub (vsub (vsub (vadd a b) c) d) f)
    (ha : |a.1| ≤ A ∧ |a.2| ≤ A) (hb : |b.1| ≤ B ∧ |b.2| ≤ B)
    (hc : |c.1| ≤ C ∧ |c.2| ≤ C) (hd : |d.1| ≤ D ∧ |d.2| ≤ D)
    (hf : |f.1| ≤ F ∧ |f.2| ≤ F) (hsum : A + B + C + D + F ≤ M) :
    |e.1| ≤ M ∧ |e.2| ≤ M := by
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [vsub, vadd] at h1 h2
  constructor
  · rw [h1]
    have t1 := abs_sub (a.1 + b.1 - c.1 - d.1) f.1
    have t2 := abs_sub (a.1 + b.1 - c.1) d.1
    have t3 := abs_sub (a.1 + b.1) c.1
    have t4 := abs_add_le a.1 b.1
    linarith only [t1, t2, t3, t4, ha.1, hb.1, hc.1, hd.1, hf.1, hsum]
  · rw [h2]
    have t1 := abs_sub (a.2 + b.2 - c.2 - d.2) f.2
    have t2 := abs_sub (a.2 + b.2 - c.2) d.2
    have t3 := abs_sub (a.2 + b.2) c.2
    have t4 := abs_add_le a.2 b.2
    linarith only [t1, t2, t3, t4, ha.2, hb.2, hc.2, hd.2, hf.2, hsum]

private lemma vsmul_unit_abs_le {s Δ : ℝ} {u : Vec2}
    (hs0 : 0 ≤ s) (hs : s ≤ Δ) (hu1 : |u.1| ≤ 1) (hu2 : |u.2| ≤ 1) :
    |(vsmul s u).1| ≤ Δ ∧ |(vsmul s u).2| ≤ Δ := by
  simp only [vsmul]
  constructor
  · rw [abs_mul, abs_of_nonneg hs0]; nlinarith only [hs0, hs, hu1, abs_nonneg u.1]
  · rw [abs_mul, abs_of_nonneg hs0]; nlinarith only [hs0, hs, hu2, abs_nonneg u.2]

private lemma vsmul_neg_unit_abs_le {s Δ : ℝ} {u : Vec2}
    (hs0 : 0 ≤ s) (hs : s ≤ Δ) (hu1 : |u.1| ≤ 1) (hu2 : |u.2| ≤ 1) :
    |(vsmul (-s) u).1| ≤ Δ ∧ |(vsmul (-s) u).2| ≤ Δ := by
  simp only [vsmul]
  constructor
  · rw [abs_mul, abs_neg, abs_of_nonneg hs0]; nlinarith only [hs0, hs, hu1, abs_nonneg u.1]
  · rw [abs_mul, abs_neg, abs_of_nonneg hs0]; nlinarith only [hs0, hs, hu2, abs_nonneg u.2]

/-- **U → D grain-boundary rigidity**: across the grain boundary inside block `n`,
`|θD(n, m) - θU(n, m)|` and both boundary contact rotation deviations `|θ(cPlus) - θU|` and
`|θ(cMinus) - θU|` are linearly bounded by `nbhdStretch ω v n m`. -/
lemma UD_boundary_bounds {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let hH : 6 ≤ blockH (ω n) := blockH_ge_six (ω n)
    let Δ := nbhdStretch ω v n m
    |θD ω v n m - θU ω v n m| ≤ 4000 * Δ ∧
    |edgeRot ω v ⟨n, false, blockH (ω n) - 2, by omega, m⟩ ⟨n, true, 0, by omega, m⟩ - θU ω v n m| ≤ 120000 * Δ ∧
    |edgeRot ω v ⟨n, false, blockH (ω n) - 1, by omega, m⟩ ⟨n, true, 1, by omega, m - 1⟩ - θU ω v n m| ≤ 120000 * Δ := by
  dsimp only
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  have hH6 := blockH_ge_six (ω n)
  set H := blockH (ω n)
  set Δ := nbhdStretch ω v n m
  have hΔ0 : 0 ≤ Δ := nbhdStretch_nonneg hf n m
  have hs_nonneg := cellStretch_nonneg hf
  -- Part 1: Parallelogram `U(H-1, m) → D(1, m-1) → D(1, m) ← U(H-1, m+1) ← U(H-1, m)`
  have hm_cm0 : (⟨n, true, 1, by omega, m - 1⟩, wBnd) ∈ upContacts ω ⟨n, false, H - 1, by omega, m⟩ := by
    unfold upContacts; simp [H]
  have hm_cm1 : (⟨n, true, 1, by omega, m⟩, wBnd) ∈ upContacts ω ⟨n, false, H - 1, by omega, m + 1⟩ := by
    unfold upContacts
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
    right; simp [H, show m + 1 - 1 = m by omega]
  have hm_cp : (⟨n, true, 0, by omega, m⟩, wBnd) ∈ upContacts ω ⟨n, false, H - 2, by omega, m⟩ := by
    unfold upContacts; simp [H]
  have hp_cm0 := sitePos_UD_cMinus ω n m
  have hp_cm1 : vsub (sitePos ω ⟨n, true, 1, by omega, m⟩)
      (sitePos ω ⟨n, false, H - 1, by omega, m + 1⟩) = cMinus := by
    have hsite : (⟨n, true, 1, by omega, m + 1 - 1⟩ : Site ω) = ⟨n, true, 1, by omega, m⟩ := site_eq rfl rfl rfl (by omega)
    rw [← hsite]; exact sitePos_UD_cMinus ω n (m + 1)
  have hp_cp := sitePos_UD_cPlus ω n m
  set w_cm0 := vsub (v ⟨n, true, 1, by omega, m - 1⟩) (v ⟨n, false, H - 1, by omega, m⟩)
  set w_cm1 := vsub (v ⟨n, true, 1, by omega, m⟩) (v ⟨n, false, H - 1, by omega, m + 1⟩)
  set w_cp := vsub (v ⟨n, true, 0, by omega, m⟩) (v ⟨n, false, H - 2, by omega, m⟩)
  set dhU := vsub (v ⟨n, false, H - 1, by omega, m + 1⟩) (v ⟨n, false, H - 1, by omega, m⟩)
  set dhD := vsub (v ⟨n, true, 1, by omega, m⟩) (v ⟨n, true, 1, by omega, m - 1⟩)
  have hpara : vsub w_cm1 w_cm0 = vsub dhD dhU := by
    unfold w_cm1 w_cm0 dhD dhU vsub; ext <;> dsimp <;> ring
  have hU_top := U_horiz_step_top hf n m
  have hD_1 := D_horiz_step_layer1 hf n m
  have hΔU : cellStretch ω v n false (m - 1) + cellStretch ω v n false m + cellStretch ω v n false (m + 1) ≤ Δ := by
    unfold Δ nbhdStretch
    linarith [hs_nonneg n false (m - 2), hs_nonneg n false (m + 2),
      hs_nonneg n true (m - 2), hs_nonneg n true (m - 1), hs_nonneg n true m,
      hs_nonneg n true (m + 1), hs_nonneg n true (m + 2),
      hs_nonneg (n + 1) false (m - 2), hs_nonneg (n + 1) false (m - 1), hs_nonneg (n + 1) false m,
      hs_nonneg (n + 1) false (m + 1), hs_nonneg (n + 1) false (m + 2),
      hs_nonneg (n + 1) true (m - 2), hs_nonneg (n + 1) true (m - 1), hs_nonneg (n + 1) true m,
      hs_nonneg (n + 1) true (m + 1), hs_nonneg (n + 1) true (m + 2)]
  have hΔD : cellStretch ω v n true (m - 2) + cellStretch ω v n true (m - 1) + cellStretch ω v n true m ≤ Δ := by
    unfold Δ nbhdStretch
    linarith [hs_nonneg n false (m - 2), hs_nonneg n false (m - 1), hs_nonneg n false m,
      hs_nonneg n false (m + 1), hs_nonneg n false (m + 2),
      hs_nonneg n true (m + 1), hs_nonneg n true (m + 2),
      hs_nonneg (n + 1) false (m - 2), hs_nonneg (n + 1) false (m - 1), hs_nonneg (n + 1) false m,
      hs_nonneg (n + 1) false (m + 1), hs_nonneg (n + 1) false (m + 2),
      hs_nonneg (n + 1) true (m - 2), hs_nonneg (n + 1) true (m - 1), hs_nonneg (n + 1) true m,
      hs_nonneg (n + 1) true (m + 1), hs_nonneg (n + 1) true (m + 2)]
  have hδ_cm0_0 : 0 ≤ dot cMinus w_cm0 := by
    have := edgeStretch_nonneg_of_flex hf hm_cm0; unfold edgeStretch at this; rwa [hp_cm0] at this
  have hδ_cm0_Δ : dot cMinus w_cm0 ≤ Δ := by
    have h1 := edgeStretch_le_cellStretch hf hm_cm0
    unfold edgeStretch at h1; rw [hp_cm0] at h1; dsimp only at h1
    have hsm : cellStretch ω v n false m ≤ Δ := by linarith [hs_nonneg n false (m - 1), hs_nonneg n false (m + 1)]
    linarith
  have hδ_cm1_0 : 0 ≤ dot cMinus w_cm1 := by
    have := edgeStretch_nonneg_of_flex hf hm_cm1; unfold edgeStretch at this; rwa [hp_cm1] at this
  have hδ_cm1_Δ : dot cMinus w_cm1 ≤ Δ := by
    have h1 := edgeStretch_le_cellStretch hf hm_cm1
    unfold edgeStretch at h1; rw [hp_cm1] at h1; dsimp only at h1
    have hsm : cellStretch ω v n false (m + 1) ≤ Δ := by linarith [hs_nonneg n false (m - 1), hs_nonneg n false m]
    linarith
  have hδ_cp_0 : 0 ≤ dot cPlus w_cp := by
    have := edgeStretch_nonneg_of_flex hf hm_cp; unfold edgeStretch at this; rwa [hp_cp] at this
  have hδ_cp_Δ : dot cPlus w_cp ≤ Δ := by
    have h1 := edgeStretch_le_cellStretch hf hm_cp
    unfold edgeStretch at h1; rw [hp_cp] at h1; dsimp only at h1
    have hsm : cellStretch ω v n false m ≤ Δ := by linarith [hs_nonneg n false (m - 1), hs_nonneg n false (m + 1)]
    linarith
  -- Dot parallelogram identity with `cMinus`: `s6 * (θD - θU) = ...`
  have hdot_para : dot cMinus w_cm1 - dot cMinus w_cm0 =
      -(1 / s7) * (dhD.1 - dhU.1) + (s6 / s7) * ((dhD.2 - L * θD ω v n m) - (dhU.2 - L * θU ω v n m)) +
      s6 * (θD ω v n m - θU ω v n m) := by
    have h1 : dot cMinus (vsub w_cm1 w_cm0) = dot cMinus (vsub dhD dhU) := congrArg (dot cMinus) hpara
    have h2 : dot cMinus (vsub w_cm1 w_cm0) = dot cMinus w_cm1 - dot cMinus w_cm0 := dot_vsub_right ..
    rw [h2] at h1; rw [h1]
    unfold dot vsub cMinus L
    have hs7 := s7_ne_zero; field_simp [hs7]; ring
  have hθDU : |θD ω v n m - θU ω v n m| ≤ 4000 * Δ := by
    have h17_half : 1 / s7 ≤ 1 / 2 := by rw [div_le_div_iff₀ s7_pos (by norm_num)]; linarith only [s7_bounds.1]
    have h67_le1 : s6 / s7 ≤ 1 := by rw [div_le_one s7_pos]; linarith only [s6_bounds.2, s7_bounds.1]
    have h1 : |dhD.1 - dhU.1| ≤ 6000 * Δ := by
      have t := abs_sub dhD.1 dhU.1; linarith only [t, hD_1.1, hU_top.1, hΔD, hΔU]
    have h2 : |(dhD.2 - L * θD ω v n m) - (dhU.2 - L * θU ω v n m)| ≤ 6000 * Δ := by
      have t := abs_sub (dhD.2 - L * θD ω v n m) (dhU.2 - L * θU ω v n m)
      linarith only [t, hD_1.2, hU_top.2, hΔD, hΔU]
    have h3 : |dot cMinus w_cm1 - dot cMinus w_cm0| ≤ Δ := by
      rw [abs_le]; constructor <;> linarith only [hδ_cm0_0, hδ_cm0_Δ, hδ_cm1_0, hδ_cm1_Δ]
    have heq : s6 * (θD ω v n m - θU ω v n m) =
        (dot cMinus w_cm1 - dot cMinus w_cm0) + (1 / s7) * (dhD.1 - dhU.1) -
        (s6 / s7) * ((dhD.2 - L * θD ω v n m) - (dhU.2 - L * θU ω v n m)) := by linarith only [hdot_para]
    have hbound2 : s6 * |θD ω v n m - θU ω v n m| ≤ 9001 * Δ := by
      have hre : s6 * |θD ω v n m - θU ω v n m| = |s6 * (θD ω v n m - θU ω v n m)| := by
        rw [abs_mul, abs_of_pos s6_pos]
      rw [hre, heq]
      have t1 := abs_sub ((dot cMinus w_cm1 - dot cMinus w_cm0) + (1 / s7) * (dhD.1 - dhU.1))
        ((s6 / s7) * ((dhD.2 - L * θD ω v n m) - (dhU.2 - L * θU ω v n m)))
      have t2 := abs_add_le (dot cMinus w_cm1 - dot cMinus w_cm0) ((1 / s7) * (dhD.1 - dhU.1))
      rw [abs_mul, abs_of_pos (div_pos one_pos s7_pos)] at t2
      rw [abs_mul, abs_of_pos (div_pos s6_pos s7_pos)] at t1
      have ha1 : (1 / s7) * |dhD.1 - dhU.1| ≤ 3000 * Δ := by
        nlinarith only [h17_half, h1, abs_nonneg (dhD.1 - dhU.1)]
      have ha2 : (s6 / s7) * |(dhD.2 - L * θD ω v n m) - (dhU.2 - L * θU ω v n m)| ≤ 6000 * Δ := by
        nlinarith only [h67_le1, h2, abs_nonneg ((dhD.2 - L * θD ω v n m) - (dhU.2 - L * θU ω v n m))]
      linarith only [t1, t2, h3, ha1, ha2]
    nlinarith only [hbound2, s6_bounds.1, abs_nonneg (θD ω v n m - θU ω v n m), hΔ0]
  -- Part 2: Closed loop `w_cp - w_cm0 = d(b1U(H-2,m)) + dhD0 - d(b1D(0,m-1))`
  set dU := vsub (v ⟨n, false, H - 1, by omega, m⟩) (v ⟨n, false, H - 2, by omega, m⟩)
  set dhD0 := vsub (v ⟨n, true, 0, by omega, m⟩) (v ⟨n, true, 0, by omega, m - 1⟩)
  set dD := vsub (v ⟨n, true, 1, by omega, m - 1⟩) (v ⟨n, true, 0, by omega, m - 1⟩)
  have hloop : vsub w_cp w_cm0 = vsub (vadd dU dhD0) dD := by
    unfold w_cp w_cm0 dU dhD0 dD vsub vadd; ext <;> dsimp <;> ring
  have hgeom_loop : vsub cPlus cMinus = vsub (vadd b1U (L, 0)) b1D := by
    unfold cPlus cMinus b1U b1D L vsub vadd
    have hs7 := s7_ne_zero; ext <;> dsimp <;> (field_simp [hs7]; try nlinarith [s7_sq]; try ring)
  set θ := θU ω v n m
  set α := dot (rot90 cPlus) w_cp - θ
  set β := dot (rot90 cMinus) w_cm0 - θ
  set errVec := vsub (vsmul α (rot90 cPlus)) (vsmul β (rot90 cMinus))
  -- Express `errVec` via deviations of `w_cp, w_cm0, dU, dhD0, dD`
  have hdecomp_cp := vec_decomp_unit cPlus w_cp normSq_cPlus
  have hdecomp_cm := vec_decomp_unit cMinus w_cm0 normSq_cMinus
  have herr_id : errVec =
      vsub (vsub (vsub (vadd (vsub dU (vsmul θ (rot90 b1U))) (vsub dhD0 (0, L * θ)))
        (vsub dD (vsmul θ (rot90 b1D)))) (vsmul (dot cPlus w_cp) cPlus))
        (vsmul (-dot cMinus w_cm0) cMinus) := by
    have h0L : vsmul θ (rot90 (L, 0)) = (0, L * θ) := by
      unfold vsmul rot90; ext <;> dsimp <;> ring
    rw [← h0L]
    exact loop_err_id cPlus cMinus b1U (L, 0) b1D w_cp w_cm0 dU dhD0 dD θ
      hloop hgeom_loop hdecomp_cp hdecomp_cm
  -- Bound each of the 5 error vectors componentwise!
  have hdU_err : |(vsub dU (vsmul θ (rot90 b1U))).1| ≤ 600 * Δ ∧
      |(vsub dU (vsmul θ (rot90 b1U))).2| ≤ 600 * Δ := by
    have hmU : (⟨n, false, H - 1, by omega, m⟩, wInt (ω n) (H - 2) 1) ∈
        upContacts ω ⟨n, false, H - 2, by omega, m⟩ := by
      unfold upContacts; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
      left; left; left; left; rw [dif_pos (by omega)]
      simp only [List.mem_singleton, Prod.mk.injEq, and_true]; exact site_eq rfl rfl (by omega) rfl
    have hpU : vsub (sitePos ω ⟨n, false, H - 1, by omega, m⟩) (sitePos ω ⟨n, false, H - 2, by omega, m⟩) = b1U := by
      have hsite : (⟨n, false, H - 2 + 1, by omega, m⟩ : Site ω) = ⟨n, false, H - 1, by omega, m⟩ := site_eq rfl rfl (by omega) rfl
      rw [← hsite]; exact sitePos_U_b1 ω n (H - 2) (by omega) m
    have hδ : |dot b1U dU| ≤ 300 * Δ := by
      have h0 := edgeStretch_nonneg_of_flex hf hmU; have h1 := edgeStretch_le_cellStretch hf hmU
      unfold edgeStretch at h0 h1; rw [hpU] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1
      have hcs : cellStretch ω v n false m ≤ Δ := by
        linarith only [hΔU, hs_nonneg n false (m - 1), hs_nonneg n false (m + 1)]
      linarith only [h1, hcs, hΔ0]
    have hθ : |dot (rot90 b1U) dU - θ| ≤ 300 * Δ := by
      have h := (U_slab_full_bounds hf n m).2 (H - 2) (by omega)
      have hrot : rotB1U ω v n (H - 2) (by omega) m = dot (rot90 b1U) dU := by
        unfold rotB1U edgeRot
        have hs : (⟨n, false, H - 2 + 1, by omega, m⟩ : Site ω) = ⟨n, false, H - 1, by omega, m⟩ := by
          exact site_eq rfl rfl (by omega) rfl
        rw [hs, hpU]
      rw [hrot] at h; linarith only [h, hΔU, hΔ0]
    have h := edge_dev_bound normSq_b1U hδ hθ
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hdD_err : |(vsub dD (vsmul θ (rot90 b1D))).1| ≤ 8500 * Δ ∧
      |(vsub dD (vsmul θ (rot90 b1D))).2| ≤ 8500 * Δ := by
    have hmD : (⟨n, true, 1, by omega, m - 1⟩, wInt (ω n) 0 1) ∈
        upContacts ω ⟨n, true, 0, by omega, m - 1⟩ := by
      unfold upContacts; simp [show 0 + 1 < blockH (ω n) by omega]
    have hpD := sitePos_D_b1 ω n 0 (by omega) (m - 1)
    have hδ : |dot b1D dD| ≤ 4250 * Δ := by
      have h0 := edgeStretch_nonneg_of_flex hf hmD; have h1 := edgeStretch_le_cellStretch hf hmD
      unfold edgeStretch at h0 h1; rw [hpD] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1
      have hcs : cellStretch ω v n true (m - 1) ≤ Δ := by
        linarith only [hΔD, hs_nonneg n true (m - 2), hs_nonneg n true m]
      linarith only [h1, hcs, hΔ0]
    have hθ : |dot (rot90 b1D) dD - θ| ≤ 4250 * Δ := by
      have h1 : dot (rot90 b1D) dD = θD ω v n (m - 1) := by unfold θD rotB1D edgeRot; rw [hpD]
      have h2 := (D_slab_full_bounds hf n m).1
      have htri := abs_sub_le (θD ω v n (m - 1)) (θD ω v n m) θ
      rw [h1]; linarith only [h2, htri, hθDU, hΔD, hΔ0]
    have h := edge_dev_bound normSq_b1D hδ hθ
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hdhD0_err : |(vsub dhD0 (0, L * θ)).1| ≤ 15000 * Δ ∧
      |(vsub dhD0 (0, L * θ)).2| ≤ 15000 * Δ := by
    have h0 := D_horiz_step_layer0 hf n m
    have hL3 : L ≤ 3 := by unfold L; linarith only [s7_bounds.2]
    unfold vsub; dsimp only; rw [sub_zero]
    refine ⟨by linarith only [h0.1, hΔD, hΔ0], ?_⟩
    have hre : dhD0.2 - L * θ = (dhD0.2 - L * θD ω v n m) + L * (θD ω v n m - θ) := by ring
    rw [hre]
    have t1 := abs_add_le (dhD0.2 - L * θD ω v n m) (L * (θD ω v n m - θ))
    rw [abs_mul, abs_of_pos L_pos] at t1
    have hLmul : L * |θD ω v n m - θ| ≤ 12000 * Δ := by
      have hm := mul_le_mul hL3 hθDU (abs_nonneg _) (by norm_num)
      linarith only [hm]
    linarith only [h0.2, hΔD, t1, hLmul, hΔ0]
  have hc_abs := cPlus_cMinus_abs_le_one
  have herr_bnd : |errVec.1| ≤ 30000 * Δ ∧ |errVec.2| ≤ 30000 * Δ :=
    errVec_five_bound herr_id hdU_err hdhD0_err hdD_err
      (vsmul_unit_abs_le hδ_cp_0 hδ_cp_Δ hc_abs.1 hc_abs.2.1)
      (vsmul_neg_unit_abs_le hδ_cm0_0 hδ_cm0_Δ hc_abs.2.2.1 hc_abs.2.2.2)
      (by linarith only [hΔ0])
  have hinv := rot90_cPlus_cMinus_bound α β errVec rfl
  refine ⟨hθDU, ?_, ?_⟩
  · have : edgeRot ω v ⟨n, false, H - 2, by omega, m⟩ ⟨n, true, 0, by omega, m⟩ - θU ω v n m = α := by
      unfold α edgeRot; rw [hp_cp]
    rw [this]; linarith only [hinv.1, herr_bnd.1, herr_bnd.2]
  · have : edgeRot ω v ⟨n, false, H - 1, by omega, m⟩ ⟨n, true, 1, by omega, m - 1⟩ - θU ω v n m = β := by
      unfold β edgeRot; rw [hp_cm0]
    rw [this]; linarith only [hinv.2, herr_bnd.1, herr_bnd.2]

/-- **D → U grain-boundary rigidity**: across the grain boundary between block `n` and block `n+1`,
`|θU(n+1, m) - θD(n, m)|` and both boundary contact rotation deviations are linearly bounded by
`nbhdStretch ω v n m`. -/
lemma DU_boundary_bounds {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let hH : 6 ≤ blockH (ω n) := blockH_ge_six (ω n)
    let hH1 : 6 ≤ blockH (ω (n + 1)) := blockH_ge_six (ω (n + 1))
    let Δ := nbhdStretch ω v n m
    |θU ω v (n + 1) m - θD ω v n m| ≤ 4000 * Δ ∧
    |edgeRot ω v ⟨n, true, blockH (ω n) - 2, by omega, m⟩ ⟨n + 1, false, 0, by omega, m⟩ - θD ω v n m| ≤ 120000 * Δ ∧
    |edgeRot ω v ⟨n, true, blockH (ω n) - 1, by omega, m⟩ ⟨n + 1, false, 1, by omega, m + 1⟩ - θD ω v n m| ≤ 120000 * Δ := by
  dsimp only
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  have hH6 := blockH_ge_six (ω n)
  have hH16 := blockH_ge_six (ω (n + 1))
  set H := blockH (ω n)
  set Δ := nbhdStretch ω v n m
  have hΔ0 : 0 ≤ Δ := nbhdStretch_nonneg hf n m
  have hs_nonneg := cellStretch_nonneg hf
  have hm_cp0 : (⟨n + 1, false, 1, by omega, m + 1⟩, wBnd) ∈ upContacts ω ⟨n, true, H - 1, by omega, m⟩ := by
    unfold upContacts; simp [H]
  have hm_cp_prev : (⟨n + 1, false, 1, by omega, m⟩, wBnd) ∈ upContacts ω ⟨n, true, H - 1, by omega, m - 1⟩ := by
    unfold upContacts
    simp only [↓reduceIte, List.mem_append]
    right; simp [H, show m - 1 + 1 = m by omega]
  have hm_cm : (⟨n + 1, false, 0, by omega, m⟩, wBnd) ∈ upContacts ω ⟨n, true, H - 2, by omega, m⟩ := by
    unfold upContacts; simp [H]
  have hp_cp0 := sitePos_DU_cPlus ω n m
  have hp_cp_prev : vsub (sitePos ω ⟨n + 1, false, 1, by omega, m⟩)
      (sitePos ω ⟨n, true, H - 1, by omega, m - 1⟩) = cPlus := by
    have hsite : (⟨n + 1, false, 1, by omega, m - 1 + 1⟩ : Site ω) = ⟨n + 1, false, 1, by omega, m⟩ := site_eq rfl rfl rfl (by omega)
    rw [← hsite]; exact sitePos_DU_cPlus ω n (m - 1)
  have hp_cm := sitePos_DU_cMinus ω n m
  set w_cp0 := vsub (v ⟨n + 1, false, 1, by omega, m + 1⟩) (v ⟨n, true, H - 1, by omega, m⟩)
  set w_cp_prev := vsub (v ⟨n + 1, false, 1, by omega, m⟩) (v ⟨n, true, H - 1, by omega, m - 1⟩)
  set w_cm := vsub (v ⟨n + 1, false, 0, by omega, m⟩) (v ⟨n, true, H - 2, by omega, m⟩)
  set dhD := vsub (v ⟨n, true, H - 1, by omega, m⟩) (v ⟨n, true, H - 1, by omega, m - 1⟩)
  set dhU := vsub (v ⟨n + 1, false, 1, by omega, m + 1⟩) (v ⟨n + 1, false, 1, by omega, m⟩)
  have hpara : vsub w_cp0 w_cp_prev = vsub dhU dhD := by
    unfold w_cp0 w_cp_prev dhU dhD vsub; ext <;> dsimp <;> ring
  have hD_top := D_horiz_step_top hf n m
  have hU_1 := U_horiz_step_layer1 hf (n + 1) m
  have hΔD : cellStretch ω v n true (m - 1) + cellStretch ω v n true m + cellStretch ω v n true (m + 1) ≤ Δ := by
    unfold Δ nbhdStretch
    linarith [hs_nonneg n false (m - 2), hs_nonneg n false (m - 1), hs_nonneg n false m,
      hs_nonneg n false (m + 1), hs_nonneg n false (m + 2),
      hs_nonneg n true (m - 2), hs_nonneg n true (m + 2),
      hs_nonneg (n + 1) false (m - 2), hs_nonneg (n + 1) false (m - 1), hs_nonneg (n + 1) false m,
      hs_nonneg (n + 1) false (m + 1), hs_nonneg (n + 1) false (m + 2),
      hs_nonneg (n + 1) true (m - 2), hs_nonneg (n + 1) true (m - 1), hs_nonneg (n + 1) true m,
      hs_nonneg (n + 1) true (m + 1), hs_nonneg (n + 1) true (m + 2)]
  have hΔU1 : cellStretch ω v (n + 1) false m + cellStretch ω v (n + 1) false (m + 1) +
      cellStretch ω v (n + 1) false (m + 2) ≤ Δ := by
    unfold Δ nbhdStretch
    linarith [hs_nonneg n false (m - 2), hs_nonneg n false (m - 1), hs_nonneg n false m,
      hs_nonneg n false (m + 1), hs_nonneg n false (m + 2),
      hs_nonneg n true (m - 2), hs_nonneg n true (m - 1), hs_nonneg n true m,
      hs_nonneg n true (m + 1), hs_nonneg n true (m + 2),
      hs_nonneg (n + 1) false (m - 2), hs_nonneg (n + 1) false (m - 1),
      hs_nonneg (n + 1) true (m - 2), hs_nonneg (n + 1) true (m - 1), hs_nonneg (n + 1) true m,
      hs_nonneg (n + 1) true (m + 1), hs_nonneg (n + 1) true (m + 2)]
  have hδ_cp0_0 : 0 ≤ dot cPlus w_cp0 := by
    have := edgeStretch_nonneg_of_flex hf hm_cp0; unfold edgeStretch at this; rwa [hp_cp0] at this
  have hδ_cp0_Δ : dot cPlus w_cp0 ≤ Δ := by
    have h1 := edgeStretch_le_cellStretch hf hm_cp0
    unfold edgeStretch at h1; rw [hp_cp0] at h1; dsimp only at h1
    have : cellStretch ω v n true m ≤ Δ := by linarith [hs_nonneg n true (m - 1), hs_nonneg n true (m + 1)]
    linarith
  have hδ_cpp_0 : 0 ≤ dot cPlus w_cp_prev := by
    have := edgeStretch_nonneg_of_flex hf hm_cp_prev; unfold edgeStretch at this; rwa [hp_cp_prev] at this
  have hδ_cpp_Δ : dot cPlus w_cp_prev ≤ Δ := by
    have h1 := edgeStretch_le_cellStretch hf hm_cp_prev
    unfold edgeStretch at h1; rw [hp_cp_prev] at h1; dsimp only at h1
    have : cellStretch ω v n true (m - 1) ≤ Δ := by linarith [hs_nonneg n true m, hs_nonneg n true (m + 1)]
    linarith
  have hδ_cm_0 : 0 ≤ dot cMinus w_cm := by
    have := edgeStretch_nonneg_of_flex hf hm_cm; unfold edgeStretch at this; rwa [hp_cm] at this
  have hδ_cm_Δ : dot cMinus w_cm ≤ Δ := by
    have h1 := edgeStretch_le_cellStretch hf hm_cm
    unfold edgeStretch at h1; rw [hp_cm] at h1; dsimp only at h1
    have : cellStretch ω v n true m ≤ Δ := by linarith [hs_nonneg n true (m - 1), hs_nonneg n true (m + 1)]
    linarith
  have hdot_para : dot cPlus w_cp0 - dot cPlus w_cp_prev =
      (1 / s7) * (dhU.1 - dhD.1) + (s6 / s7) * ((dhU.2 - L * θU ω v (n + 1) m) - (dhD.2 - L * θD ω v n m)) +
      s6 * (θU ω v (n + 1) m - θD ω v n m) := by
    have h1 : dot cPlus (vsub w_cp0 w_cp_prev) = dot cPlus (vsub dhU dhD) := congrArg (dot cPlus) hpara
    have h2 : dot cPlus (vsub w_cp0 w_cp_prev) = dot cPlus w_cp0 - dot cPlus w_cp_prev := dot_vsub_right ..
    rw [h2] at h1; rw [h1]
    unfold dot vsub cPlus L
    have hs7 := s7_ne_zero; field_simp [hs7]; ring
  have hθUD : |θU ω v (n + 1) m - θD ω v n m| ≤ 4000 * Δ := by
    have h17_half : 1 / s7 ≤ 1 / 2 := by rw [div_le_div_iff₀ s7_pos (by norm_num)]; linarith [s7_bounds.1]
    have h67_le1 : s6 / s7 ≤ 1 := by rw [div_le_one s7_pos]; linarith [s6_bounds.2, s7_bounds.1]
    have h1 : |dhU.1 - dhD.1| ≤ 6000 * Δ := by
      have := abs_sub dhU.1 dhD.1; linarith [hU_1.1, hD_top.1]
    have h2 : |(dhU.2 - L * θU ω v (n + 1) m) - (dhD.2 - L * θD ω v n m)| ≤ 6000 * Δ := by
      have := abs_sub (dhU.2 - L * θU ω v (n + 1) m) (dhD.2 - L * θD ω v n m)
      linarith [hU_1.2, hD_top.2]
    have h3 : |dot cPlus w_cp0 - dot cPlus w_cp_prev| ≤ Δ := by
      rw [abs_le]; constructor <;> linarith
    have heq : s6 * (θU ω v (n + 1) m - θD ω v n m) =
        (dot cPlus w_cp0 - dot cPlus w_cp_prev) - (1 / s7) * (dhU.1 - dhD.1) -
        (s6 / s7) * ((dhU.2 - L * θU ω v (n + 1) m) - (dhD.2 - L * θD ω v n m)) := by linarith
    have hbound2 : s6 * |θU ω v (n + 1) m - θD ω v n m| ≤ 9001 * Δ := by
      have hre : s6 * |θU ω v (n + 1) m - θD ω v n m| = |s6 * (θU ω v (n + 1) m - θD ω v n m)| := by
        rw [abs_mul, abs_of_pos s6_pos]
      rw [hre, heq]
      have t1 := abs_sub ((dot cPlus w_cp0 - dot cPlus w_cp_prev) - (1 / s7) * (dhU.1 - dhD.1))
        ((s6 / s7) * ((dhU.2 - L * θU ω v (n + 1) m) - (dhD.2 - L * θD ω v n m)))
      have t2 := abs_sub (dot cPlus w_cp0 - dot cPlus w_cp_prev) ((1 / s7) * (dhU.1 - dhD.1))
      rw [abs_mul, abs_of_pos (div_pos one_pos s7_pos)] at t2
      rw [abs_mul, abs_of_pos (div_pos s6_pos s7_pos)] at t1
      have ha1 : (1 / s7) * |dhU.1 - dhD.1| ≤ 3000 * Δ := by nlinarith [abs_nonneg (dhU.1 - dhD.1)]
      have ha2 : (s6 / s7) * |(dhU.2 - L * θU ω v (n + 1) m) - (dhD.2 - L * θD ω v n m)| ≤ 6000 * Δ := by
        nlinarith [abs_nonneg ((dhU.2 - L * θU ω v (n + 1) m) - (dhD.2 - L * θD ω v n m))]
      linarith
    nlinarith [s6_bounds.1, abs_nonneg (θU ω v (n + 1) m - θD ω v n m)]
  -- Part 2: Closed loop `w_cp0 - w_cm = dhU0 + dU - dD`
  set dD := vsub (v ⟨n, true, H - 1, by omega, m⟩) (v ⟨n, true, H - 2, by omega, m⟩)
  set dhU0 := vsub (v ⟨n + 1, false, 0, by omega, m + 1⟩) (v ⟨n + 1, false, 0, by omega, m⟩)
  set dU := vsub (v ⟨n + 1, false, 1, by omega, m + 1⟩) (v ⟨n + 1, false, 0, by omega, m + 1⟩)
  have hloop : vsub w_cp0 w_cm = vsub (vadd dhU0 dU) dD := by
    unfold w_cp0 w_cm dD dhU0 dU vsub vadd; ext <;> dsimp <;> ring
  have hgeom_loop : vsub cPlus cMinus = vsub (vadd (L, 0) b1U) b1D := by
    unfold cPlus cMinus b1U b1D L vsub vadd
    have hs7 := s7_ne_zero; ext <;> dsimp <;> (field_simp [hs7]; try nlinarith [s7_sq]; try ring)
  set θ := θD ω v n m
  set α := dot (rot90 cPlus) w_cp0 - θ
  set β := dot (rot90 cMinus) w_cm - θ
  set errVec := vsub (vsmul α (rot90 cPlus)) (vsmul β (rot90 cMinus))
  have hdecomp_cp := vec_decomp_unit cPlus w_cp0 normSq_cPlus
  have hdecomp_cm := vec_decomp_unit cMinus w_cm normSq_cMinus
  have herr_id : errVec =
      vsub (vsub (vsub (vadd (vsub dhU0 (0, L * θ)) (vsub dU (vsmul θ (rot90 b1U))))
        (vsub dD (vsmul θ (rot90 b1D)))) (vsmul (dot cPlus w_cp0) cPlus))
        (vsmul (-dot cMinus w_cm) cMinus) := by
    have h0L : vsmul θ (rot90 (L, 0)) = (0, L * θ) := by
      unfold vsmul rot90; ext <;> dsimp <;> ring
    rw [← h0L]
    exact loop_err_id cPlus cMinus (L, 0) b1U b1D w_cp0 w_cm dhU0 dU dD θ
      hloop hgeom_loop hdecomp_cp hdecomp_cm
  have hdD_err : |(vsub dD (vsmul θ (rot90 b1D))).1| ≤ 600 * Δ ∧
      |(vsub dD (vsmul θ (rot90 b1D))).2| ≤ 600 * Δ := by
    have hmD : (⟨n, true, H - 1, by omega, m⟩, wInt (ω n) (H - 2) 1) ∈
        upContacts ω ⟨n, true, H - 2, by omega, m⟩ := by
      unfold upContacts; simp only [↓reduceIte, List.mem_append]
      left; left; left; left; rw [dif_pos (by omega)]
      simp only [List.mem_singleton, Prod.mk.injEq, and_true]; exact site_eq rfl rfl (by omega) rfl
    have hpD : vsub (sitePos ω ⟨n, true, H - 1, by omega, m⟩) (sitePos ω ⟨n, true, H - 2, by omega, m⟩) = b1D := by
      have hsite : (⟨n, true, H - 2 + 1, by omega, m⟩ : Site ω) = ⟨n, true, H - 1, by omega, m⟩ := site_eq rfl rfl (by omega) rfl
      rw [← hsite]; exact sitePos_D_b1 ω n (H - 2) (by omega) m
    have hδ : |dot b1D dD| ≤ 300 * Δ := by
      have h0 := edgeStretch_nonneg_of_flex hf hmD; have h1 := edgeStretch_le_cellStretch hf hmD
      unfold edgeStretch at h0 h1; rw [hpD] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1
      have : cellStretch ω v n true m ≤ Δ := by linarith [hs_nonneg n true (m - 1), hs_nonneg n true (m + 1)]
      linarith
    have hθ : |dot (rot90 b1D) dD - θ| ≤ 300 * Δ := by
      have h := (D_slab_full_bounds hf n m).2 (H - 2) (by omega)
      have hrot : rotB1D ω v n (H - 2) (by omega) m = dot (rot90 b1D) dD := by
        unfold rotB1D edgeRot
        have hs : (⟨n, true, H - 2 + 1, by omega, m⟩ : Site ω) = ⟨n, true, H - 1, by omega, m⟩ := by
          exact site_eq rfl rfl (by omega) rfl
        rw [hs, hpD]
      rw [hrot] at h; linarith
    have h := edge_dev_bound normSq_b1D hδ hθ
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hdU_err : |(vsub dU (vsmul θ (rot90 b1U))).1| ≤ 8500 * Δ ∧
      |(vsub dU (vsmul θ (rot90 b1U))).2| ≤ 8500 * Δ := by
    have hmU : (⟨n + 1, false, 1, by omega, m + 1⟩, wInt (ω (n + 1)) 0 1) ∈
        upContacts ω ⟨n + 1, false, 0, by omega, m + 1⟩ := by
      unfold upContacts; simp [show 0 + 1 < blockH (ω (n + 1)) by omega]
    have hpU := sitePos_U_b1 ω (n + 1) 0 (by omega) (m + 1)
    have hδ : |dot b1U dU| ≤ 4250 * Δ := by
      have h0 := edgeStretch_nonneg_of_flex hf hmU; have h1 := edgeStretch_le_cellStretch hf hmU
      unfold edgeStretch at h0 h1; rw [hpU] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1
      have hcs : cellStretch ω v (n + 1) false (m + 1) ≤ Δ := by
        linarith only [hΔU1, hs_nonneg (n + 1) false m, hs_nonneg (n + 1) false (m + 2)]
      linarith only [h1, hcs, hΔ0]
    have hθ : |dot (rot90 b1U) dU - θ| ≤ 4250 * Δ := by
      have h1 : dot (rot90 b1U) dU = θU ω v (n + 1) (m + 1) := by unfold θU rotB1U edgeRot; rw [hpU]
      have h2 := (U_slab_full_bounds hf (n + 1) m).1
      have htri := abs_sub_le (θU ω v (n + 1) (m + 1)) (θU ω v (n + 1) m) θ
      rw [h1]; linarith only [h2, htri, hθUD, hΔU1, hΔ0]
    have h := edge_dev_bound normSq_b1U hδ hθ
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hdhU0_err : |(vsub dhU0 (0, L * θ)).1| ≤ 15000 * Δ ∧
      |(vsub dhU0 (0, L * θ)).2| ≤ 15000 * Δ := by
    have h0 := U_horiz_step_layer0 hf (n + 1) m
    have hL3 : L ≤ 3 := by unfold L; linarith only [s7_bounds.2]
    unfold vsub; dsimp only; rw [sub_zero]
    refine ⟨by linarith only [h0.1, hΔU1, hΔ0], ?_⟩
    have hre : dhU0.2 - L * θ = (dhU0.2 - L * θU ω v (n + 1) m) + L * (θU ω v (n + 1) m - θ) := by ring
    rw [hre]
    have t1 := abs_add_le (dhU0.2 - L * θU ω v (n + 1) m) (L * (θU ω v (n + 1) m - θ))
    rw [abs_mul, abs_of_pos L_pos] at t1
    have hLmul : L * |θU ω v (n + 1) m - θ| ≤ 12000 * Δ := by
      have hm := mul_le_mul hL3 hθUD (abs_nonneg _) (by norm_num)
      linarith only [hm]
    linarith only [h0.2, hΔU1, t1, hLmul, hΔ0]
  have hc_abs := cPlus_cMinus_abs_le_one
  have herr_bnd : |errVec.1| ≤ 30000 * Δ ∧ |errVec.2| ≤ 30000 * Δ :=
    errVec_five_bound herr_id hdhU0_err hdU_err hdD_err
      (vsmul_unit_abs_le hδ_cp0_0 hδ_cp0_Δ hc_abs.1 hc_abs.2.1)
      (vsmul_neg_unit_abs_le hδ_cm_0 hδ_cm_Δ hc_abs.2.2.1 hc_abs.2.2.2)
      (by linarith only [hΔ0])
  have hinv := rot90_cPlus_cMinus_bound α β errVec rfl
  refine ⟨hθUD, ?_, ?_⟩
  · have : edgeRot ω v ⟨n, true, H - 2, by omega, m⟩ ⟨n + 1, false, 0, by omega, m⟩ - θD ω v n m = β := by
      unfold β edgeRot; rw [hp_cm]
    rw [this]; linarith only [hinv.2, herr_bnd.1, herr_bnd.2]
  · have : edgeRot ω v ⟨n, true, H - 1, by omega, m⟩ ⟨n + 1, false, 1, by omega, m + 1⟩ - θD ω v n m = α := by
      unfold α edgeRot; rw [hp_cp0]
    rw [this]; linarith only [hinv.1, herr_bnd.1, herr_bnd.2]

/-- Vertical block step `U(n, 0, m) → U(n+1, 0, m)`:
`v(U(n+1, 0, m)) - v(U(n, 0, m)) = (-blockHeight(ω n) * θU(n, m), 0) + O(nbhdStretch)`. -/
lemma vert_step_bounds {ω : ℤ → Bool} {vf : Vec2 → Vec2}
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf) (n m : ℤ) :
    let v : Site ω → Vec2 := fun s => vf (sitePos ω s)
    let h0 : 0 < blockH (ω n) := by have := blockH_ge_six (ω n); omega
    let h0' : 0 < blockH (ω (n + 1)) := by have := blockH_ge_six (ω (n + 1)); omega
    let dv := vsub (v ⟨n + 1, false, 0, h0', m⟩) (v ⟨n, false, 0, h0, m⟩)
    let Δ := nbhdStretch ω v n m
    |dv.1 + blockHeight (ω n) * θU ω v n m| ≤ 600000 * Δ ∧
    |dv.2| ≤ 600000 * Δ := by
  dsimp only
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  have hH6 := blockH_ge_six (ω n)
  have hH9 := blockH_le_nine (ω n)
  have hH16 := blockH_ge_six (ω (n + 1))
  set H := blockH (ω n)
  set Δ := nbhdStretch ω v n m
  set θ := θU ω v n m
  have hΔ0 : 0 ≤ Δ := nbhdStretch_nonneg hf n m
  have hs_nonneg := cellStretch_nonneg hf
  have hΔU : cellStretch ω v n false (m - 1) + cellStretch ω v n false m + cellStretch ω v n false (m + 1) ≤ Δ := by
    unfold Δ nbhdStretch
    linarith [hs_nonneg n false (m - 2), hs_nonneg n false (m + 2),
      hs_nonneg n true (m - 2), hs_nonneg n true (m - 1), hs_nonneg n true m,
      hs_nonneg n true (m + 1), hs_nonneg n true (m + 2),
      hs_nonneg (n + 1) false (m - 2), hs_nonneg (n + 1) false (m - 1), hs_nonneg (n + 1) false m,
      hs_nonneg (n + 1) false (m + 1), hs_nonneg (n + 1) false (m + 2),
      hs_nonneg (n + 1) true (m - 2), hs_nonneg (n + 1) true (m - 1), hs_nonneg (n + 1) true m,
      hs_nonneg (n + 1) true (m + 1), hs_nonneg (n + 1) true (m + 2)]
  have hΔD : cellStretch ω v n true (m - 1) + cellStretch ω v n true m + cellStretch ω v n true (m + 1) ≤ Δ := by
    unfold Δ nbhdStretch
    linarith [hs_nonneg n false (m - 2), hs_nonneg n false (m - 1), hs_nonneg n false m,
      hs_nonneg n false (m + 1), hs_nonneg n false (m + 2),
      hs_nonneg n true (m - 2), hs_nonneg n true (m + 2),
      hs_nonneg (n + 1) false (m - 2), hs_nonneg (n + 1) false (m - 1), hs_nonneg (n + 1) false m,
      hs_nonneg (n + 1) false (m + 1), hs_nonneg (n + 1) false (m + 2),
      hs_nonneg (n + 1) true (m - 2), hs_nonneg (n + 1) true (m - 1), hs_nonneg (n + 1) true m,
      hs_nonneg (n + 1) true (m + 1), hs_nonneg (n + 1) true (m + 2)]
  have hUD := UD_boundary_bounds hf n m
  have hDU := DU_boundary_bounds hf n m
  -- Step 1: Climb U-slab from layer `0` to layer `H - 2`
  have hU_climb : ∀ (j : ℕ) (hj : j < H),
      |(vsub (v ⟨n, false, j, hj, m⟩) (v ⟨n, false, 0, by omega, m⟩)).1 - (j : ℝ) * (θ * (rot90 b1U).1)| ≤ 600 * (j : ℝ) * Δ ∧
      |(vsub (v ⟨n, false, j, hj, m⟩) (v ⟨n, false, 0, by omega, m⟩)).2 - (j : ℝ) * (θ * (rot90 b1U).2)| ≤ 600 * (j : ℝ) * Δ := by
    intro j
    induction j with
    | zero => intro _; unfold vsub; simp
    | succ j ih =>
      intro hj
      have hj0 : j < H := by omega
      have hprev := ih hj0
      set d := vsub (v ⟨n, false, j + 1, hj, m⟩) (v ⟨n, false, j, hj0, m⟩)
      have hm : (⟨n, false, j + 1, hj, m⟩, wInt (ω n) j 1) ∈ upContacts ω ⟨n, false, j, hj0, m⟩ := by
        unfold upContacts; simp [H, hj]
      have hp := sitePos_U_b1 ω n j hj m
      have hδ : |dot b1U d| ≤ 300 * Δ := by
        have h0 := edgeStretch_nonneg_of_flex hf hm; have h1 := edgeStretch_le_cellStretch hf hm
        unfold edgeStretch at h0 h1; rw [hp] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1
        have : cellStretch ω v n false m ≤ Δ := by linarith [hs_nonneg n false (m - 1), hs_nonneg n false (m + 1)]
        linarith
      have hθ : |dot (rot90 b1U) d - θ| ≤ 300 * Δ := by
        have h := (U_slab_full_bounds hf n m).2 j hj
        unfold rotB1U edgeRot at h; rw [hp] at h; linarith
      have hed := edge_dev_bound normSq_b1U hδ hθ
      simp only [vsub, vsmul] at hed hprev ⊢
      push_cast
      constructor
      · have hre : (v ⟨n, false, j + 1, hj, m⟩).1 - (v ⟨n, false, 0, by omega, m⟩).1 -
            ((j : ℝ) + 1) * (θ * (rot90 b1U).1) =
            ((v ⟨n, false, j, hj0, m⟩).1 - (v ⟨n, false, 0, by omega, m⟩).1 - (j : ℝ) * (θ * (rot90 b1U).1)) +
            (d.1 - θ * (rot90 b1U).1) := by unfold d vsub; dsimp only; ring
        rw [hre]
        have := abs_add_le ((v ⟨n, false, j, hj0, m⟩).1 - (v ⟨n, false, 0, by omega, m⟩).1 - (j : ℝ) * (θ * (rot90 b1U).1))
          (d.1 - θ * (rot90 b1U).1)
        linarith [hprev.1, hed.1]
      · have hre : (v ⟨n, false, j + 1, hj, m⟩).2 - (v ⟨n, false, 0, by omega, m⟩).2 -
            ((j : ℝ) + 1) * (θ * (rot90 b1U).2) =
            ((v ⟨n, false, j, hj0, m⟩).2 - (v ⟨n, false, 0, by omega, m⟩).2 - (j : ℝ) * (θ * (rot90 b1U).2)) +
            (d.2 - θ * (rot90 b1U).2) := by unfold d vsub; dsimp only; ring
        rw [hre]
        have := abs_add_le ((v ⟨n, false, j, hj0, m⟩).2 - (v ⟨n, false, 0, by omega, m⟩).2 - (j : ℝ) * (θ * (rot90 b1U).2))
          (d.2 - θ * (rot90 b1U).2)
        linarith [hprev.2, hed.2]
  -- Step 2: Climb D-slab from layer `0` to layer `H - 2`
  have hD_climb : ∀ (j : ℕ) (hj : j < H),
      |(vsub (v ⟨n, true, j, hj, m⟩) (v ⟨n, true, 0, by omega, m⟩)).1 - (j : ℝ) * (θ * (rot90 b1D).1)| ≤ 8600 * (j : ℝ) * Δ ∧
      |(vsub (v ⟨n, true, j, hj, m⟩) (v ⟨n, true, 0, by omega, m⟩)).2 - (j : ℝ) * (θ * (rot90 b1D).2)| ≤ 8600 * (j : ℝ) * Δ := by
    intro j
    induction j with
    | zero => intro _; unfold vsub; simp
    | succ j ih =>
      intro hj
      have hj0 : j < H := by omega
      have hprev := ih hj0
      set d := vsub (v ⟨n, true, j + 1, hj, m⟩) (v ⟨n, true, j, hj0, m⟩)
      have hm : (⟨n, true, j + 1, hj, m⟩, wInt (ω n) j 1) ∈ upContacts ω ⟨n, true, j, hj0, m⟩ := by
        unfold upContacts; simp [H, hj]
      have hp := sitePos_D_b1 ω n j hj m
      have hδ : |dot b1D d| ≤ 4300 * Δ := by
        have h0 := edgeStretch_nonneg_of_flex hf hm; have h1 := edgeStretch_le_cellStretch hf hm
        unfold edgeStretch at h0 h1; rw [hp] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1
        have : cellStretch ω v n true m ≤ Δ := by linarith [hs_nonneg n true (m - 1), hs_nonneg n true (m + 1)]
        linarith
      have hθ : |dot (rot90 b1D) d - θ| ≤ 4300 * Δ := by
        have h := (D_slab_full_bounds hf n m).2 j hj
        unfold rotB1D edgeRot at h; rw [hp] at h
        have htri := abs_sub_le (dot (rot90 b1D) d) (θD ω v n m) θ
        linarith [hUD.1]
      have hed := edge_dev_bound normSq_b1D hδ hθ
      simp only [vsub, vsmul] at hed hprev ⊢
      push_cast
      constructor
      · have hre : (v ⟨n, true, j + 1, hj, m⟩).1 - (v ⟨n, true, 0, by omega, m⟩).1 -
            ((j : ℝ) + 1) * (θ * (rot90 b1D).1) =
            ((v ⟨n, true, j, hj0, m⟩).1 - (v ⟨n, true, 0, by omega, m⟩).1 - (j : ℝ) * (θ * (rot90 b1D).1)) +
            (d.1 - θ * (rot90 b1D).1) := by unfold d vsub; dsimp only; ring
        rw [hre]
        have := abs_add_le ((v ⟨n, true, j, hj0, m⟩).1 - (v ⟨n, true, 0, by omega, m⟩).1 - (j : ℝ) * (θ * (rot90 b1D).1))
          (d.1 - θ * (rot90 b1D).1)
        linarith [hprev.1, hed.1]
      · have hre : (v ⟨n, true, j + 1, hj, m⟩).2 - (v ⟨n, true, 0, by omega, m⟩).2 -
            ((j : ℝ) + 1) * (θ * (rot90 b1D).2) =
            ((v ⟨n, true, j, hj0, m⟩).2 - (v ⟨n, true, 0, by omega, m⟩).2 - (j : ℝ) * (θ * (rot90 b1D).2)) +
            (d.2 - θ * (rot90 b1D).2) := by unfold d vsub; dsimp only; ring
        rw [hre]
        have := abs_add_le ((v ⟨n, true, j, hj0, m⟩).2 - (v ⟨n, true, 0, by omega, m⟩).2 - (j : ℝ) * (θ * (rot90 b1D).2))
          (d.2 - θ * (rot90 b1D).2)
        linarith [hprev.2, hed.2]
  -- Step 3: U → D boundary edge `cPlus`
  set w_cp := vsub (v ⟨n, true, 0, by omega, m⟩) (v ⟨n, false, H - 2, by omega, m⟩)
  have hcp_err : |(vsub w_cp (vsmul θ (rot90 cPlus))).1| ≤ 240000 * Δ ∧
      |(vsub w_cp (vsmul θ (rot90 cPlus))).2| ≤ 240000 * Δ := by
    have hm : (⟨n, true, 0, by omega, m⟩, wBnd) ∈ upContacts ω ⟨n, false, H - 2, by omega, m⟩ := by
      unfold upContacts; simp [H]
    have hp := sitePos_UD_cPlus ω n m
    have hδ : |dot cPlus w_cp| ≤ 120000 * Δ := by
      have h0 := edgeStretch_nonneg_of_flex hf hm; have h1 := edgeStretch_le_cellStretch hf hm
      unfold edgeStretch at h0 h1; rw [hp] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1
      have : cellStretch ω v n false m ≤ Δ := by linarith [hs_nonneg n false (m - 1), hs_nonneg n false (m + 1)]
      linarith
    have hθ : |dot (rot90 cPlus) w_cp - θ| ≤ 120000 * Δ := by
      have h := hUD.2.1; unfold edgeRot at h; rwa [hp] at h
    have h := edge_dev_bound normSq_cPlus hδ hθ; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  -- Step 4: D → U boundary edge `cMinus`
  set w_cm := vsub (v ⟨n + 1, false, 0, by omega, m⟩) (v ⟨n, true, H - 2, by omega, m⟩)
  have hcm_err : |(vsub w_cm (vsmul θ (rot90 cMinus))).1| ≤ 248000 * Δ ∧
      |(vsub w_cm (vsmul θ (rot90 cMinus))).2| ≤ 248000 * Δ := by
    have hm : (⟨n + 1, false, 0, by omega, m⟩, wBnd) ∈ upContacts ω ⟨n, true, H - 2, by omega, m⟩ := by
      unfold upContacts; simp [H]
    have hp := sitePos_DU_cMinus ω n m
    have hδ : |dot cMinus w_cm| ≤ 124000 * Δ := by
      have h0 := edgeStretch_nonneg_of_flex hf hm; have h1 := edgeStretch_le_cellStretch hf hm
      unfold edgeStretch at h0 h1; rw [hp] at h0 h1; rw [abs_of_nonneg h0]; dsimp only at h1
      have : cellStretch ω v n true m ≤ Δ := by linarith [hs_nonneg n true (m - 1), hs_nonneg n true (m + 1)]
      linarith
    have hθ : |dot (rot90 cMinus) w_cm - θ| ≤ 124000 * Δ := by
      have h := hDU.2.1; unfold edgeRot at h; rw [hp] at h
      have htri := abs_sub_le (dot (rot90 cMinus) w_cm) (θD ω v n m) θ
      linarith [hUD.1]
    have h := edge_dev_bound normSq_cMinus hδ hθ; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  -- Step 5: Exact geometric sum `((H-2) b1U + cPlus + (H-2) b1D + cMinus) = (0, blockHeight (ω n))`
  have hgeom1 : ((H - 2 : ℕ) : ℝ) * (rot90 b1U).1 + (rot90 cPlus).1 +
      ((H - 2 : ℕ) : ℝ) * (rot90 b1D).1 + (rot90 cMinus).1 = -blockHeight (ω n) := by
    change ((H - 2 : ℕ) : ℝ) * (rot90 b1U).1 + (rot90 cPlus).1 +
      ((H - 2 : ℕ) : ℝ) * (rot90 b1D).1 + (rot90 cMinus).1 = -(2 * slabSpan H)
    rw [slabSpan_formula H (by omega)]
    unfold rot90 b1U b1D cPlus cMinus dy1; dsimp only; ring
  have hgeom2 : ((H - 2 : ℕ) : ℝ) * (rot90 b1U).2 + (rot90 cPlus).2 +
      ((H - 2 : ℕ) : ℝ) * (rot90 b1D).2 + (rot90 cMinus).2 = 0 := by
    unfold rot90 b1U b1D cPlus cMinus; dsimp only; ring
  have hU_top := hU_climb (H - 2) (by omega)
  have hD_top := hD_climb (H - 2) (by omega)
  have hH2_le7 : ((H - 2 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (by omega : H - 2 ≤ 7)
  have hU1 : |(vsub (v ⟨n, false, H - 2, by omega, m⟩) (v ⟨n, false, 0, by omega, m⟩)).1 -
      ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1U).1)| ≤ 4200 * Δ := by nlinarith [hU_top.1]
  have hU2 : |(vsub (v ⟨n, false, H - 2, by omega, m⟩) (v ⟨n, false, 0, by omega, m⟩)).2 -
      ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1U).2)| ≤ 4200 * Δ := by nlinarith [hU_top.2]
  have hD1 : |(vsub (v ⟨n, true, H - 2, by omega, m⟩) (v ⟨n, true, 0, by omega, m⟩)).1 -
      ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1D).1)| ≤ 60200 * Δ := by nlinarith [hD_top.1]
  have hD2 : |(vsub (v ⟨n, true, H - 2, by omega, m⟩) (v ⟨n, true, 0, by omega, m⟩)).2 -
      ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1D).2)| ≤ 60200 * Δ := by nlinarith [hD_top.2]
  constructor
  · have hre : (vsub (v ⟨n + 1, false, 0, by omega, m⟩) (v ⟨n, false, 0, by omega, m⟩)).1 +
        blockHeight (ω n) * θ =
        ((vsub (v ⟨n, false, H - 2, by omega, m⟩) (v ⟨n, false, 0, by omega, m⟩)).1 -
          ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1U).1)) +
        (vsub w_cp (vsmul θ (rot90 cPlus))).1 +
        ((vsub (v ⟨n, true, H - 2, by omega, m⟩) (v ⟨n, true, 0, by omega, m⟩)).1 -
          ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1D).1)) +
        (vsub w_cm (vsmul θ (rot90 cMinus))).1 := by
      have hg := congrArg (θ * ·) hgeom1; simp only [w_cp, w_cm, vsub, vsmul] at *; linarith
    rw [hre]
    have t1 := abs_add_le (((vsub (v ⟨n, false, H - 2, by omega, m⟩) (v ⟨n, false, 0, by omega, m⟩)).1 -
          ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1U).1)) + (vsub w_cp (vsmul θ (rot90 cPlus))).1 +
        ((vsub (v ⟨n, true, H - 2, by omega, m⟩) (v ⟨n, true, 0, by omega, m⟩)).1 -
          ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1D).1))) (vsub w_cm (vsmul θ (rot90 cMinus))).1
    have t2 := abs_add_le (((vsub (v ⟨n, false, H - 2, by omega, m⟩) (v ⟨n, false, 0, by omega, m⟩)).1 -
          ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1U).1)) + (vsub w_cp (vsmul θ (rot90 cPlus))).1)
        ((vsub (v ⟨n, true, H - 2, by omega, m⟩) (v ⟨n, true, 0, by omega, m⟩)).1 -
          ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1D).1))
    have t3 := abs_add_le ((vsub (v ⟨n, false, H - 2, by omega, m⟩) (v ⟨n, false, 0, by omega, m⟩)).1 -
          ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1U).1)) (vsub w_cp (vsmul θ (rot90 cPlus))).1
    linarith [hcp_err.1, hcm_err.1]
  · have hre : (vsub (v ⟨n + 1, false, 0, by omega, m⟩) (v ⟨n, false, 0, by omega, m⟩)).2 =
        ((vsub (v ⟨n, false, H - 2, by omega, m⟩) (v ⟨n, false, 0, by omega, m⟩)).2 -
          ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1U).2)) +
        (vsub w_cp (vsmul θ (rot90 cPlus))).2 +
        ((vsub (v ⟨n, true, H - 2, by omega, m⟩) (v ⟨n, true, 0, by omega, m⟩)).2 -
          ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1D).2)) +
        (vsub w_cm (vsmul θ (rot90 cMinus))).2 := by
      have hg := congrArg (θ * ·) hgeom2; simp only [w_cp, w_cm, vsub, vsmul] at *; linarith
    rw [hre]
    have t1 := abs_add_le (((vsub (v ⟨n, false, H - 2, by omega, m⟩) (v ⟨n, false, 0, by omega, m⟩)).2 -
          ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1U).2)) + (vsub w_cp (vsmul θ (rot90 cPlus))).2 +
        ((vsub (v ⟨n, true, H - 2, by omega, m⟩) (v ⟨n, true, 0, by omega, m⟩)).2 -
          ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1D).2))) (vsub w_cm (vsmul θ (rot90 cMinus))).2
    have t2 := abs_add_le (((vsub (v ⟨n, false, H - 2, by omega, m⟩) (v ⟨n, false, 0, by omega, m⟩)).2 -
          ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1U).2)) + (vsub w_cp (vsmul θ (rot90 cPlus))).2)
        ((vsub (v ⟨n, true, H - 2, by omega, m⟩) (v ⟨n, true, 0, by omega, m⟩)).2 -
          ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1D).2))
    have t3 := abs_add_le ((vsub (v ⟨n, false, H - 2, by omega, m⟩) (v ⟨n, false, 0, by omega, m⟩)).2 -
          ((H - 2 : ℕ) : ℝ) * (θ * (rot90 b1U).2)) (vsub w_cp (vsmul θ (rot90 cPlus))).2
    linarith [hcp_err.2, hcm_err.2]

/-! ### Section 5: Exact Bar Rigidity & Collective Jamming -/

private lemma int_const_of_step {f : ℤ → ℝ} (h : ∀ z : ℤ, f (z + 1) = f z) (z : ℤ) :
    f z = f 0 := by
  induction z using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [h, ih]
  | pred k ih =>
    have h1 := h (-(k : ℤ) - 1)
    have h2 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
    rw [h2] at h1
    linarith

/-- Exact global bar rigidity: if `vf` is an infinitesimal flex with zero stretch on every
active contact, then `vf` is an exact global infinitesimal rigid motion `θ · J(p) + c`. -/
theorem sigma7_barRigid (ω : ℤ → Bool) (vf : Vec2 → Vec2)
    (hf : IsInfinitesimalFlex (Sigma7Packing ω) vf)
    (h0 : ∀ (i j : Site ω) (w : ℝ), (j, w) ∈ upContacts ω i →
      edgeStretch ω (fun s => vf (sitePos ω s)) i j = 0) :
    ∃ (θ : ℝ) (c : Vec2), ∀ i : Site ω,
      vf (sitePos ω i) = vadd (vsmul θ (rot90 (sitePos ω i))) c := by
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  have hcell0 : ∀ n isD m, cellStretch ω (fun s => vf (sitePos ω s)) n isD m = 0 := by
    intro n isD m
    unfold cellStretch
    have hl : ∀ (l : List (Fin (blockH (ω n)))),
        (l.map (fun k => ((upContacts ω ⟨n, isD, k.val, k.isLt, m⟩).map (fun p =>
          edgeStretch ω v ⟨n, isD, k.val, k.isLt, m⟩ p.1)).sum)).sum = 0 := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, ih, add_zero]
        have hu : ∀ (u : List (Site ω × ℝ)),
            (∀ p ∈ u, p ∈ upContacts ω ⟨n, isD, a.val, a.isLt, m⟩) →
            (u.map (fun p => edgeStretch ω v ⟨n, isD, a.val, a.isLt, m⟩ p.1)).sum = 0 := by
          intro u hu
          induction u with
          | nil => simp
          | cons b s ihs =>
            simp only [List.map_cons, List.sum_cons, h0 _ _ _ (hu b (List.mem_cons_self ..)), zero_add]
            exact ihs (fun p hp => hu p (List.mem_cons_of_mem b hp))
        exact hu _ (fun _ hp => hp)
    exact hl _
  have hnbhd0 : ∀ n m, nbhdStretch ω (fun s => vf (sitePos ω s)) n m = 0 := by
    intro n m; unfold nbhdStretch; simp [hcell0]
  -- All `θU n m` and `θD n m` equal the single constant `θ := θU ω v 0 0`
  set θ := θU ω v 0 0
  have hθU_m : ∀ n m, θU ω (fun s => vf (sitePos ω s)) n (m + 1) = θU ω (fun s => vf (sitePos ω s)) n m := by
    intro n m
    have h := (U_slab_full_bounds hf n m).1
    dsimp only at h
    rw [hcell0, hcell0, hcell0, add_zero, add_zero, mul_zero] at h
    have : θU ω v n (m + 1) - θU ω v n m = 0 := abs_nonpos_iff.mp h
    linarith
  have hθD_eq_U : ∀ n m, θD ω (fun s => vf (sitePos ω s)) n m = θU ω (fun s => vf (sitePos ω s)) n m := by
    intro n m
    have h := (UD_boundary_bounds hf n m).1
    rw [hnbhd0, mul_zero] at h
    have : θD ω v n m - θU ω v n m = 0 := abs_nonpos_iff.mp h
    linarith
  have hθU_n : ∀ n, θU ω (fun s => vf (sitePos ω s)) (n + 1) 0 = θU ω (fun s => vf (sitePos ω s)) n 0 := by
    intro n
    have h := (DU_boundary_bounds hf n 0).1
    rw [hnbhd0, mul_zero] at h
    have : θU ω v (n + 1) 0 - θD ω v n 0 = 0 := abs_nonpos_iff.mp h
    linarith [hθD_eq_U n 0]
  have hθU_const : ∀ n m, θU ω (fun s => vf (sitePos ω s)) n m = θ := by
    intro n m
    calc θU ω (fun s => vf (sitePos ω s)) n m = θU ω (fun s => vf (sitePos ω s)) n 0 :=
          int_const_of_step (f := fun z => θU ω (fun s => vf (sitePos ω s)) n z) (hθU_m n) m
      _ = θU ω (fun s => vf (sitePos ω s)) 0 0 :=
          int_const_of_step (f := fun z => θU ω (fun s => vf (sitePos ω s)) z 0) hθU_n n
  have hθD_const : ∀ n m, θD ω (fun s => vf (sitePos ω s)) n m = θ := by
    intro n m; rw [hθD_eq_U, hθU_const]
  -- Helper: rigid relation `v j - v i = θ * rot90(pos j - pos i)` along any active contact with `rot = θ`
  have hstep_vec : ∀ i j : Site ω,
      normSq (vsub (sitePos ω j) (sitePos ω i)) = 1 →
      edgeStretch ω v i j = 0 →
      edgeRot ω v i j = θ →
      v j = vadd (v i) (vsmul θ (rot90 (vsub (sitePos ω j) (sitePos ω i)))) := by
    intro i j he hst hrt
    have hd := vec_decomp_unit (vsub (sitePos ω j) (sitePos ω i)) (vsub (v j) (v i)) he
    unfold edgeStretch at hst; unfold edgeRot at hrt
    rw [hst, hrt] at hd
    have h1 := congrArg Prod.fst hd; have h2 := congrArg Prod.snd hd
    simp only [vsub, vadd, vsmul, rot90] at h1 h2 ⊢
    ext <;> dsimp <;> linarith
  -- Rigid motion at base site `U(n, 0, m)`
  set c : Vec2 := v ⟨0, false, 0, by have := blockH_ge_six (ω 0); omega, 0⟩
  have hbase_step_m : ∀ n m,
      v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, m + 1⟩ =
      vadd (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, m⟩) (0, L * θ) := by
    intro n m
    have h := U_horiz_step_layer0 hf n m
    dsimp only at h
    rw [hcell0, hcell0, hcell0, add_zero, add_zero, mul_zero, hθU_const] at h
    have h1 : (vsub (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, m + 1⟩)
        (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, m⟩)).1 = 0 := abs_nonpos_iff.mp h.1
    have h2 : (vsub (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, m + 1⟩)
        (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, m⟩)).2 - L * θ = 0 := abs_nonpos_iff.mp h.2
    simp only [vsub, vadd] at h1 h2 ⊢
    ext <;> dsimp <;> linarith
  have hbase_step_n : ∀ n,
      v ⟨n + 1, false, 0, by have := blockH_ge_six (ω (n + 1)); omega, 0⟩ =
      vadd (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, 0⟩) (-blockHeight (ω n) * θ, 0) := by
    intro n
    have h := vert_step_bounds hf n 0
    dsimp only at h
    rw [hnbhd0, mul_zero, hθU_const] at h
    have h1 : (vsub (v ⟨n + 1, false, 0, by have := blockH_ge_six (ω (n + 1)); omega, 0⟩)
        (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, 0⟩)).1 + blockHeight (ω n) * θ = 0 :=
      abs_nonpos_iff.mp h.1
    have h2 : (vsub (v ⟨n + 1, false, 0, by have := blockH_ge_six (ω (n + 1)); omega, 0⟩)
        (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, 0⟩)).2 = 0 := abs_nonpos_iff.mp h.2
    simp only [vsub, vadd] at h1 h2 ⊢
    ext <;> dsimp <;> linarith
  -- Define residual `r(i) := v(i) - θ * rot90(pos(i))` and show `r(i) = c` for all `i`!
  have hr_eq_iff : ∀ i j : Site ω,
      v j = vadd (v i) (vsmul θ (rot90 (vsub (sitePos ω j) (sitePos ω i)))) →
      vsub (v j) (vsmul θ (rot90 (sitePos ω j))) = vsub (v i) (vsmul θ (rot90 (sitePos ω i))) := by
    intro i j hij
    have h1 := congrArg Prod.fst hij; have h2 := congrArg Prod.snd hij
    simp only [vsub, vadd, vsmul, rot90] at h1 h2 ⊢
    ext <;> dsimp <;> linarith
  have hr_base0 : ∀ n : ℤ,
      vsub (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, 0⟩)
        (vsmul θ (rot90 (sitePos ω ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, 0⟩))) = c := by
    intro n
    have hstep1 : ∀ z : ℤ,
        (vsub (v ⟨z + 1, false, 0, by have := blockH_ge_six (ω (z + 1)); omega, 0⟩)
          (vsmul θ (rot90 (sitePos ω ⟨z + 1, false, 0, by have := blockH_ge_six (ω (z + 1)); omega, 0⟩)))).1 =
        (vsub (v ⟨z, false, 0, by have := blockH_ge_six (ω z); omega, 0⟩)
          (vsmul θ (rot90 (sitePos ω ⟨z, false, 0, by have := blockH_ge_six (ω z); omega, 0⟩)))).1 := by
      intro z
      have hb := congrArg Prod.fst (hbase_step_n z)
      simp only [vsub, vadd, vsmul, rot90, sitePos] at hb ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_mul, Nat.cast_zero, add_zero,
        blockBaseY_succ] at hb ⊢
      linarith
    have hstep2 : ∀ z : ℤ,
        (vsub (v ⟨z + 1, false, 0, by have := blockH_ge_six (ω (z + 1)); omega, 0⟩)
          (vsmul θ (rot90 (sitePos ω ⟨z + 1, false, 0, by have := blockH_ge_six (ω (z + 1)); omega, 0⟩)))).2 =
        (vsub (v ⟨z, false, 0, by have := blockH_ge_six (ω z); omega, 0⟩)
          (vsmul θ (rot90 (sitePos ω ⟨z, false, 0, by have := blockH_ge_six (ω z); omega, 0⟩)))).2 := by
      intro z
      have hb := congrArg Prod.snd (hbase_step_n z)
      simp only [vsub, vadd, vsmul, rot90, sitePos] at hb ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_mul, Nat.cast_zero, add_zero] at hb ⊢
      linarith
    have h1 := int_const_of_step (f := fun z => (vsub (v ⟨z, false, 0, by have := blockH_ge_six (ω z); omega, 0⟩) (vsmul θ (rot90 (sitePos ω ⟨z, false, 0, by have := blockH_ge_six (ω z); omega, 0⟩)))).1) hstep1 n
    have h2 := int_const_of_step (f := fun z => (vsub (v ⟨z, false, 0, by have := blockH_ge_six (ω z); omega, 0⟩) (vsmul θ (rot90 (sitePos ω ⟨z, false, 0, by have := blockH_ge_six (ω z); omega, 0⟩)))).2) hstep2 n
    have hpos0 : sitePos ω ⟨0, false, 0, by have := blockH_ge_six (ω 0); omega, 0⟩ = (0, 0) := by
      unfold sitePos; simp
    rw [hpos0] at h1 h2
    unfold vsub vsmul rot90 at h1 h2
    simp only [neg_zero, mul_zero, sub_zero] at h1 h2
    exact Prod.ext h1 h2
  have hr_base : ∀ n m : ℤ,
      vsub (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, m⟩)
        (vsmul θ (rot90 (sitePos ω ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, m⟩))) = c := by
    intro n m
    have hstep1 : ∀ z : ℤ,
        (vsub (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, z + 1⟩)
          (vsmul θ (rot90 (sitePos ω ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, z + 1⟩)))).1 =
        (vsub (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, z⟩)
          (vsmul θ (rot90 (sitePos ω ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, z⟩)))).1 := by
      intro z
      have hb := congrArg Prod.fst (hbase_step_m n z)
      simp only [vsub, vadd, vsmul, rot90, sitePos] at hb ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero] at hb ⊢
      linarith
    have hstep2 : ∀ z : ℤ,
        (vsub (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, z + 1⟩)
          (vsmul θ (rot90 (sitePos ω ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, z + 1⟩)))).2 =
        (vsub (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, z⟩)
          (vsmul θ (rot90 (sitePos ω ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, z⟩)))).2 := by
      intro z
      have hb := congrArg Prod.snd (hbase_step_m n z)
      simp only [vsub, vadd, vsmul, rot90, sitePos] at hb ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero,
        Int.cast_add, Int.cast_one] at hb ⊢
      linarith
    have h1 := int_const_of_step (f := fun z => (vsub (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, z⟩) (vsmul θ (rot90 (sitePos ω ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, z⟩)))).1) hstep1 m
    have h2 := int_const_of_step (f := fun z => (vsub (v ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, z⟩) (vsmul θ (rot90 (sitePos ω ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, z⟩)))).2) hstep2 m
    exact Prod.ext (h1.trans (congrArg Prod.fst (hr_base0 n))) (h2.trans (congrArg Prod.snd (hr_base0 n)))
  have hr_U : ∀ (n m : ℤ) (k : ℕ) (hk : k < blockH (ω n)),
      vsub (v ⟨n, false, k, hk, m⟩) (vsmul θ (rot90 (sitePos ω ⟨n, false, k, hk, m⟩))) = c := by
    intro n m k
    induction k with
    | zero => intro _; exact hr_base n m
    | succ k ih =>
      intro hk
      have hk0 : k < blockH (ω n) := by omega
      have hm : (⟨n, false, k + 1, hk, m⟩, wInt (ω n) k 1) ∈ upContacts ω ⟨n, false, k, hk0, m⟩ := by
        unfold upContacts; simp [hk]
      have hrt : edgeRot ω v ⟨n, false, k, hk0, m⟩ ⟨n, false, k + 1, hk, m⟩ = θ := by
        have h := (U_slab_full_bounds hf n m).2 k hk
        dsimp only at h
        rw [hcell0, hcell0, hcell0, add_zero, add_zero, mul_zero, hθU_const] at h
        have : rotB1U ω v n k hk m - θ = 0 := abs_nonpos_iff.mp h
        unfold rotB1U at this; linarith
      have hv := hstep_vec _ _ (by rw [sitePos_U_b1]; exact normSq_b1U) (h0 _ _ _ hm) hrt
      exact (hr_eq_iff _ _ hv).trans (ih hk0)
  have hr_D : ∀ (n m : ℤ) (k : ℕ) (hk : k < blockH (ω n)),
      vsub (v ⟨n, true, k, hk, m⟩) (vsmul θ (rot90 (sitePos ω ⟨n, true, k, hk, m⟩))) = c := by
    intro n m k
    have hH6 := blockH_ge_six (ω n)
    induction k with
    | zero =>
      intro hk
      have hm : (⟨n, true, 0, hk, m⟩, wBnd) ∈ upContacts ω ⟨n, false, blockH (ω n) - 2, by omega, m⟩ := by
        unfold upContacts; simp
      have hrt : edgeRot ω v ⟨n, false, blockH (ω n) - 2, by omega, m⟩ ⟨n, true, 0, hk, m⟩ = θ := by
        have h := (UD_boundary_bounds hf n m).2.1
        rw [hnbhd0, mul_zero, hθU_const] at h
        have := abs_nonpos_iff.mp h; linarith
      have hv := hstep_vec _ _ (by rw [sitePos_UD_cPlus]; exact normSq_cPlus) (h0 _ _ _ hm) hrt
      exact (hr_eq_iff _ _ hv).trans (hr_U n m (blockH (ω n) - 2) (by omega))
    | succ k ih =>
      intro hk
      have hk0 : k < blockH (ω n) := by omega
      have hm : (⟨n, true, k + 1, hk, m⟩, wInt (ω n) k 1) ∈ upContacts ω ⟨n, true, k, hk0, m⟩ := by
        unfold upContacts; simp [hk]
      have hrt : edgeRot ω v ⟨n, true, k, hk0, m⟩ ⟨n, true, k + 1, hk, m⟩ = θ := by
        have h := (D_slab_full_bounds hf n m).2 k hk
        dsimp only at h
        rw [hcell0, hcell0, hcell0, add_zero, add_zero, mul_zero, hθD_const] at h
        have : rotB1D ω v n k hk m - θ = 0 := abs_nonpos_iff.mp h
        unfold rotB1D at this; linarith
      have hv := hstep_vec _ _ (by rw [sitePos_D_b1]; exact normSq_b1D) (h0 _ _ _ hm) hrt
      exact (hr_eq_iff _ _ hv).trans (ih hk0)
  refine ⟨θ, c, fun i => ?_⟩
  have hr : vsub (v i) (vsmul θ (rot90 (sitePos ω i))) = c := by
    rcases i with ⟨n, isD, k, hk, m⟩
    cases isD
    · exact hr_U n m k hk
    · exact hr_D n m k hk
  have h1 := congrArg Prod.fst hr; have h2 := congrArg Prod.snd hr
  simp only [v, vsub, vadd, vsmul] at h1 h2 ⊢
  ext <;> dsimp <;> linarith

/-- **Collective jamming**: no finite subset of spheres in `Sigma7Packing ω` can undergo a
nontrivial infinitesimal displacement while all remaining spheres stay fixed. -/
theorem sigma7_collectivelyJammed (ω : ℤ → Bool) : IsCollectivelyJammed (Sigma7Packing ω) := by
  intro F vf hflex hsupp
  -- Find a bounding integer `B : ℕ` so that every `p ∈ F` with `p = sitePos ω i` has
  -- `|i.blk| < B` and `|i.horz| < B`.
  have hB_ex : ∃ B : ℕ, ∀ i : Site ω, sitePos ω i ∈ F →
      -(B : ℤ) < i.blk ∧ i.blk < (B : ℤ) ∧ -(B : ℤ) < i.horz ∧ i.horz < (B : ℤ) := by
    classical
    -- Map each `p ∈ F` to `max (|i.blk|, |i.horz|) + 1` if `p = sitePos ω i`, else `0`
    let rad : Vec2 → ℕ := fun p =>
      if h : ∃ i : Site ω, sitePos ω i = p then
        let i := Classical.choose h
        max i.blk.natAbs i.horz.natAbs + 1
      else 0
    refine ⟨F.sup rad + 1, fun i hi => ?_⟩
    have hle : rad (sitePos ω i) ≤ F.sup rad := Finset.le_sup (f := rad) hi
    have hex : ∃ j : Site ω, sitePos ω j = sitePos ω i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := sitePos_injective ω (Classical.choose_spec hex)
    have hrad : rad (sitePos ω i) = max i.blk.natAbs i.horz.natAbs + 1 := by
      simp only [rad, dif_pos hex, hch]
    rw [hrad] at hle
    have hb1 : i.blk.natAbs ≤ F.sup rad := by omega
    have hb2 : i.horz.natAbs ≤ F.sup rad := by omega
    omega
  rcases hB_ex with ⟨B, hB⟩
  set v : Site ω → Vec2 := fun s => vf (sitePos ω s)
  -- Show `edgeStretch ω v i j = 0` for EVERY active contact `(i → j)` by taking a box `[-R, R+1)²`
  -- enclosing both `F` and `{i, j}` with a 2-cell zero buffer!
  have hstretch0 : ∀ (i j : Site ω) (w : ℝ), (j, w) ∈ upContacts ω i → edgeStretch ω v i j = 0 := by
    intro i j w hij
    set R : ℕ := max B (max i.blk.natAbs i.horz.natAbs) + 3
    set S := boxSites ω (-(R : ℤ)) ((R : ℤ) + 1) (-(R : ℤ)) ((R : ℤ) + 1)
    have hiS : i ∈ S := by rw [mem_boxSites]; omega
    have hjS : j ∈ S := by
      have hst := upContacts_step_bounds hij
      rw [mem_boxSites]; omega
    have hwork := finset_work_boundary ω S v
    -- Every boundary term on `S` vanishes because `v s = (0, 0)` whenever `s` has a neighbor outside `S`!
    have hzero_out : ∀ s ∈ S,
        ((upContacts ω s).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω s)) (v s))).sum = 0 ∧
        ((downContacts ω s).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω s)) (v s))).sum = 0 := by
      intro s hs
      have hvs_if : ∀ (l : List (Site ω × ℝ)),
          (∀ p ∈ l, p.1 ∉ S → v s = (0, 0)) →
          (l.map (fun p => if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω s)) (v s))).sum = 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, ih (fun p hp => hl p (List.mem_cons_of_mem a hp)), add_zero]
          split_ifs with ha
          · rfl
          · rw [hl a (List.mem_cons_self ..) ha]; unfold dot; ring
      constructor
      · apply hvs_if; rintro ⟨t, wt⟩ hmt ht_out
        have hst := upContacts_step_bounds hmt
        have hs_box := (mem_boxSites ..).mp hs
        have hnotF : sitePos ω s ∉ F := by
          intro hF
          have := hB s hF
          have : t ∈ S := by rw [mem_boxSites]; omega
          exact ht_out this
        exact hsupp (sitePos ω s) ⟨s, rfl⟩ hnotF
      · apply hvs_if; rintro ⟨t, wt⟩ hmt ht_out
        have hst := downContacts_step_bounds hmt
        have hs_box := (mem_boxSites ..).mp hs
        have hnotF : sitePos ω s ∉ F := by
          intro hF
          have := hB s hF
          have : t ∈ S := by rw [mem_boxSites]; omega
          exact ht_out this
        exact hsupp (sitePos ω s) ⟨s, rfl⟩ hnotF
    have hrhs0 :
        ∑ s ∈ S, ((upContacts ω s).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω s)) (v s))).sum +
        ∑ s ∈ S, ((downContacts ω s).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω s)) (v s))).sum = 0 := by
      rw [Finset.sum_eq_zero (fun s hs => (hzero_out s hs).1),
          Finset.sum_eq_zero (fun s hs => (hzero_out s hs).2), add_zero]
    rw [hrhs0] at hwork
    -- Every term on the LHS of `hwork` is `≥ 0`, so `w * edgeStretch ω v i j = 0`!
    have hlhs_nonneg : ∀ s ∈ S, 0 ≤ ((upContacts ω s).map (fun p =>
        if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω s)) (vsub (v p.1) (v s)) else 0)).sum := by
      intro s _
      apply list_sum_nonneg_of_mem; rintro ⟨t, wt⟩ hmt
      split_ifs
      · exact mul_nonneg (by linarith [(mem_upContacts_isContact hmt).2.1])
          (edgeStretch_nonneg_of_flex hflex hmt)
      · exact le_rfl
    have hi_sum0 : ((upContacts ω i).map (fun p =>
        if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (vsub (v p.1) (v i)) else 0)).sum = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hlhs_nonneg).mp hwork i hiS
    have hterm_le : w * edgeStretch ω v i j ≤ ((upContacts ω i).map (fun p =>
        if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (vsub (v p.1) (v i)) else 0)).sum := by
      have h1 := single_le_list_sum_of_nonneg (upContacts ω i)
        (fun p => if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (vsub (v p.1) (v i)) else 0)
        (by
          rintro ⟨t, wt⟩ hmt; split_ifs
          · exact mul_nonneg (by linarith [(mem_upContacts_isContact hmt).2.1])
              (edgeStretch_nonneg_of_flex hflex hmt)
          · exact le_rfl) hij
      simpa [hjS, edgeStretch] using h1
    have hst_ge0 := edgeStretch_nonneg_of_flex hflex hij
    have hw_ge := (mem_upContacts_isContact hij).2.1
    nlinarith
  -- Apply exact global bar rigidity!
  obtain ⟨θ, c, hrigid⟩ := sigma7_barRigid ω vf hflex hstretch0
  -- Evaluate at two sites outside `F`: `U(0, 0, B)` and `U(0, 0, B + 1)`
  have hH0 := blockH_ge_six (ω 0)
  set i1 : Site ω := ⟨0, false, 0, by omega, (B : ℤ)⟩
  set i2 : Site ω := ⟨0, false, 0, by omega, (B : ℤ) + 1⟩
  have hv1 : vf (sitePos ω i1) = (0, 0) :=
    hsupp _ ⟨i1, rfl⟩ (fun hF => by have := hB i1 hF; dsimp only [i1] at this; omega)
  have hv2 : vf (sitePos ω i2) = (0, 0) :=
    hsupp _ ⟨i2, rfl⟩ (fun hF => by have := hB i2 hF; dsimp only [i2] at this; omega)
  have hr1 := hrigid i1; rw [hv1] at hr1
  have hr2 := hrigid i2; rw [hv2] at hr2
  have hp1 : sitePos ω i1 = ((B : ℝ) * L, 0) := by unfold sitePos i1; simp
  have hp2 : sitePos ω i2 = (((B : ℝ) + 1) * L, 0) := by unfold sitePos i2; simp
  rw [hp1] at hr1; rw [hp2] at hr2
  have h1a := congrArg Prod.fst hr1; have h1b := congrArg Prod.snd hr1
  have h2a := congrArg Prod.fst hr2; have h2b := congrArg Prod.snd hr2
  unfold vadd vsmul rot90 at h1a h1b h2a h2b; dsimp only at h1a h1b h2a h2b
  have hθL : θ * L = 0 := by linarith
  have hθ0 : θ = 0 := (mul_eq_zero.mp hθL).resolve_right L_ne_zero
  have hc0 : c = (0, 0) := by
    rw [hθ0] at h1a h1b; exact Prod.ext (by linarith) (by linarith)
  rintro p ⟨i, rfl⟩
  rw [hrigid i, hθ0, hc0]
  unfold vadd vsmul; simp

/-! ### Section 6: Global Strict Jamming (`A.isSkewSymm`) via Discrete Telescoping -/

private lemma sum_nbhdStretch_le (ω : ℤ → Bool) (v : Site ω → Vec2) (K : ℕ) (hK : 8 ≤ K)
    (hnonneg : ∀ n isD m, 0 ≤ cellStretch ω v n isD m) :
    ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
      nbhdStretch ω v n m ≤
    10 * ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 1), ∑ m ∈ Finset.Ico (1 : ℤ) ((K : ℤ) - 1),
      (cellStretch ω v n false m + cellStretch ω v n true m) := by
  set f : ℤ → ℤ → ℝ := fun n m => cellStretch ω v n false m + cellStretch ω v n true m
  have hf_nonneg : ∀ n m, 0 ≤ f n m := fun n m => add_nonneg (hnonneg n false m) (hnonneg n true m)
  have hshift : ∀ (dn dm : ℤ), 0 ≤ dn → dn ≤ 1 → -2 ≤ dm → dm ≤ 2 →
      ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
        f (n + dn) (m + dm) ≤
      ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 1), ∑ m ∈ Finset.Ico (1 : ℤ) ((K : ℤ) - 1), f n m := by
    intro dn dm hdn0 hdn1 hdm0 hdm1
    have hre :
        ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          f (n + dn) (m + dm) =
        ∑ n ∈ Finset.Ico dn ((K : ℤ) - 2 + dn), ∑ m ∈ Finset.Ico (3 + dm) ((K : ℤ) - 3 + dm),
          f n m := by
      have h1 : ∀ n : ℤ,
          ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), f (n + dn) (m + dm) =
          ∑ m ∈ Finset.Ico (3 + dm) ((K : ℤ) - 3 + dm), f (n + dn) m := by
        intro n
        refine Finset.sum_bij (fun m _ => m + dm) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
        · intro a _ b _ h; omega
        · intro y hy; simp only [Finset.mem_Ico] at hy
          exact ⟨y - dm, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro _ _; rfl
      rw [Finset.sum_congr rfl (fun n _ => h1 n)]
      refine Finset.sum_bij (fun n _ => n + dn) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro a _ b _ h; omega
      · intro y hy; simp only [Finset.mem_Ico] at hy
        exact ⟨y - dn, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro _ _; rfl
    rw [hre]
    have hsub_n : Finset.Ico dn ((K : ℤ) - 2 + dn) ⊆ Finset.Ico (0 : ℤ) ((K : ℤ) - 1) := by
      intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
    have hsub_m : Finset.Ico (3 + dm) ((K : ℤ) - 3 + dm) ⊆ Finset.Ico (1 : ℤ) ((K : ℤ) - 1) := by
      intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub_n
      (fun n _ _ => Finset.sum_nonneg (fun m _ => hf_nonneg n m)))
    apply Finset.sum_le_sum; intro n _
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun m _ _ => hf_nonneg n m)
  have hdecomp : ∀ n m : ℤ,
      nbhdStretch ω v n m =
      f (n + 0) (m + (-2)) + f (n + 0) (m + (-1)) + f (n + 0) (m + 0) +
      f (n + 0) (m + 1) + f (n + 0) (m + 2) +
      f (n + 1) (m + (-2)) + f (n + 1) (m + (-1)) + f (n + 1) (m + 0) +
      f (n + 1) (m + 1) + f (n + 1) (m + 2) := by
    intro n m
    have h1 : m + (-2) = m - 2 := by omega
    have h2 : m + (-1) = m - 1 := by omega
    rw [h1, h2, add_zero, add_zero]
    unfold nbhdStretch f; ring
  have hsum_eq :
      ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
        nbhdStretch ω v n m =
      (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), f (n + 0) (m + (-2))) +
      (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), f (n + 0) (m + (-1))) +
      (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), f (n + 0) (m + 0)) +
      (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), f (n + 0) (m + 1)) +
      (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), f (n + 0) (m + 2)) +
      (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), f (n + 1) (m + (-2))) +
      (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), f (n + 1) (m + (-1))) +
      (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), f (n + 1) (m + 0)) +
      (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), f (n + 1) (m + 1)) +
      (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), f (n + 1) (m + 2)) := by
    simp only [hdecomp, Finset.sum_add_distrib]
  rw [hsum_eq]
  have b1 := hshift 0 (-2) (by omega) (by omega) (by omega) (by omega)
  have b2 := hshift 0 (-1) (by omega) (by omega) (by omega) (by omega)
  have b3 := hshift 0 0 (by omega) (by omega) (by omega) (by omega)
  have b4 := hshift 0 1 (by omega) (by omega) (by omega) (by omega)
  have b5 := hshift 0 2 (by omega) (by omega) (by omega) (by omega)
  have b6 := hshift 1 (-2) (by omega) (by omega) (by omega) (by omega)
  have b7 := hshift 1 (-1) (by omega) (by omega) (by omega) (by omega)
  have b8 := hshift 1 0 (by omega) (by omega) (by omega) (by omega)
  have b9 := hshift 1 1 (by omega) (by omega) (by omega) (by omega)
  have b10 := hshift 1 2 (by omega) (by omega) (by omega) (by omega)
  linarith

private lemma sum_Ico_telescope (g : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (g (k + 1) - g k) = g b - g a := by
  obtain ⟨d, rfl⟩ := Int.exists_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : a + ↑(d + 1) = (a + ↑d) + 1 := by push_cast; ring
    rw [h1, Ico_int_add_one _ _ (by omega), Finset.sum_insert (by simp), ih (by omega)]
    ring

/-- **Global strict jamming**: for any non-volume-increasing macroscopic strain `A` (`tr(A) ≤ 0`)
and any uniformly bounded microscopic displacement field `u`, if `v(p) = A p + u(p)` is an
infinitesimal flex of `Sigma7Packing ω`, then `A` is skew-symmetric (`A + Aᵀ = 0`). -/
theorem sigma7_globallyStrictlyJammed (ω : ℤ → Bool) :
    IsGloballyStrictlyJammed (Sigma7Packing ω) := by
  intro A u M htr hu hflex
  obtain ⟨htr0, C, hC0, hstretch_sum⟩ :=
    global_flex_trace_zero_and_stretch_bound ω A u M htr hu hflex
  set v : Site ω → Vec2 := fun s => vadd (A.mulVec (sitePos ω s)) (u (sitePos ω s))
  set base : ℤ → ℤ → Site ω := fun n m => ⟨n, false, 0, by have := blockH_ge_six (ω n); omega, m⟩
  have hpos_base : ∀ n m, sitePos ω (base n m) = ((m : ℝ) * L, blockBaseY ω n) := by
    intro n m; unfold sitePos base; simp
  have hu_coord : ∀ s : Site ω, |(u (sitePos ω s)).1| ≤ 1 + M ∧ |(u (sitePos ω s)).2| ≤ 1 + M := by
    intro s
    have h := hu _ ⟨s, rfl⟩
    unfold normSq dot at h
    constructor <;> rw [abs_le] <;> constructor <;>
      nlinarith [sq_nonneg ((u (sitePos ω s)).1 - 1), sq_nonneg ((u (sitePos ω s)).1 + 1),
        sq_nonneg ((u (sitePos ω s)).2 - 1), sq_nonneg ((u (sitePos ω s)).2 + 1),
        sq_nonneg (u (sitePos ω s)).1, sq_nonneg (u (sitePos ω s)).2]
  have hM0 : 0 ≤ 1 + M := by
    have := (hu_coord (base 0 0)).1; linarith [abs_nonneg (u (sitePos ω (base 0 0))).1]
  have hcell_nn : ∀ n isD m, 0 ≤ cellStretch ω v n isD m := fun n isD m =>
    cellStretch_nonneg hflex n isD m
  have hnbhd_sum : ∀ K : ℕ, 8 ≤ K →
      ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
        nbhdStretch ω v n m ≤ 10 * C * (K : ℝ) := by
    intro K hK
    have h1 := sum_nbhdStretch_le ω v K hK hcell_nn
    have h2 := hstretch_sum K (by omega)
    linarith
  -- Step 1: Prove `A.a11 = 0` by telescoping `|(v(base n (m+1)) - v(base n m)).1| ≤ 3000 * Δ`!
  have ha11 : A.a11 = 0 := by
    by_contra hne
    have hpos : 0 < |A.a11| * L := mul_pos (abs_pos.mpr hne) L_pos
    set D : ℝ := 2 * (1 + M) + 30000 * C
    obtain ⟨K, hK⟩ := exists_nat_gt (max 8 (6 + (D + 1) / (|A.a11| * L) * 4))
    have hK8 : 8 ≤ K := by
      have : (8 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
      exact_mod_cast le_of_lt this
    -- Pointwise horizontal `x`-difference bound
    have hpt : ∀ n m : ℤ,
        |(v (base n (m + 1))).1 - (v (base n m)).1| ≤ 3000 * nbhdStretch ω v n m := by
      intro n m
      have h := (U_horiz_step_layer0 hflex n m).1
      have hle : cellStretch ω v n false m + cellStretch ω v n false (m + 1) +
          cellStretch ω v n false (m + 2) ≤ nbhdStretch ω v n m := by
        unfold nbhdStretch
        have := cellStretch_nonneg hflex
        linarith [this n false (m - 2), this n false (m - 1),
          this n true (m - 2), this n true (m - 1), this n true m,
          this n true (m + 1), this n true (m + 2),
          this (n + 1) false (m - 2), this (n + 1) false (m - 1), this (n + 1) false m,
          this (n + 1) false (m + 1), this (n + 1) false (m + 2),
          this (n + 1) true (m - 2), this (n + 1) true (m - 1), this (n + 1) true m,
          this (n + 1) true (m + 1), this (n + 1) true (m + 2)]
      simp only [vsub, base] at h ⊢; linarith
    -- Sum over `n ∈ [0, K-2)` and `m ∈ [3, K-3)`
    have hsum_abs :
        |∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          ((v (base n (m + 1))).1 - (v (base n m)).1)| ≤ 30000 * C * (K : ℝ) := by
      calc |∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
              ((v (base n (m + 1))).1 - (v (base n m)).1)|
          ≤ ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), |∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
              ((v (base n (m + 1))).1 - (v (base n m)).1)| := Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
              |(v (base n (m + 1))).1 - (v (base n m)).1| :=
            Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs ..)
        _ ≤ ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
              (3000 * nbhdStretch ω v n m) :=
            Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun m _ => hpt n m))
        _ = 3000 * ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
              nbhdStretch ω v n m := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; rw [Finset.mul_sum]
        _ ≤ 30000 * C * (K : ℝ) := by linarith [hnbhd_sum K hK8]
    -- Telescope inner sum!
    have htele :
        ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          ((v (base n (m + 1))).1 - (v (base n m)).1) =
        ((K : ℝ) - 2) * ((K : ℝ) - 6) * L * A.a11 +
        ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2),
          ((u (sitePos ω (base n ((K : ℤ) - 3)))).1 - (u (sitePos ω (base n 3))).1) := by
      have hinner : ∀ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2),
          ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), ((v (base n (m + 1))).1 - (v (base n m)).1) =
          ((K : ℝ) - 6) * L * A.a11 +
          ((u (sitePos ω (base n ((K : ℤ) - 3)))).1 - (u (sitePos ω (base n 3))).1) := by
        intro n _
        rw [sum_Ico_telescope (fun m => (v (base n m)).1) 3 ((K : ℤ) - 3) (by omega)]
        unfold v vadd Mat2.mulVec
        rw [hpos_base, hpos_base]; dsimp only
        push_cast; ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, Int.card_Ico,
          sub_zero, nsmul_eq_mul]
      have hcard : (((K : ℤ) - 2).toNat : ℝ) = (K : ℝ) - 2 := by
        have h1 : (((K : ℤ) - 2).toNat : ℤ) = (K : ℤ) - 2 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      rw [hcard]; ring
    have hu_sum :
        |∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2),
          ((u (sitePos ω (base n ((K : ℤ) - 3)))).1 - (u (sitePos ω (base n 3))).1)| ≤
        2 * (1 + M) * (K : ℝ) := by
      refine le_trans (Finset.abs_sum_le_sum_abs ..) ?_
      have hle : ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2),
          |(u (sitePos ω (base n ((K : ℤ) - 3)))).1 - (u (sitePos ω (base n 3))).1| ≤
          ∑ _n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), (2 * (1 + M)) := by
        apply Finset.sum_le_sum; intro n _
        have := abs_sub (u (sitePos ω (base n ((K : ℤ) - 3)))).1 (u (sitePos ω (base n 3))).1
        linarith [(hu_coord (base n ((K : ℤ) - 3))).1, (hu_coord (base n 3)).1]
      refine le_trans hle ?_
      rw [Finset.sum_const, Int.card_Ico, sub_zero, nsmul_eq_mul]
      have hcard : (((K : ℤ) - 2).toNat : ℝ) = (K : ℝ) - 2 := by
        have h1 : (((K : ℤ) - 2).toNat : ℤ) = (K : ℤ) - 2 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      rw [hcard]; nlinarith
    have hmain : ((K : ℝ) - 2) * ((K : ℝ) - 6) * (|A.a11| * L) ≤ D * (K : ℝ) := by
      have hK8r0 : (8 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK8
      have hK2 : 0 ≤ (K : ℝ) - 2 := by linarith
      have hK6 : 0 ≤ (K : ℝ) - 6 := by linarith
      have hrew : |((K : ℝ) - 2) * ((K : ℝ) - 6) * L * A.a11| =
          ((K : ℝ) - 2) * ((K : ℝ) - 6) * (|A.a11| * L) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hK2, abs_of_nonneg hK6, abs_of_pos L_pos]; ring
      have htri := abs_sub (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          ((v (base n (m + 1))).1 - (v (base n m)).1))
          (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2),
          ((u (sitePos ω (base n ((K : ℤ) - 3)))).1 - (u (sitePos ω (base n 3))).1))
      have heq : (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          ((v (base n (m + 1))).1 - (v (base n m)).1)) -
          (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2),
          ((u (sitePos ω (base n ((K : ℤ) - 3)))).1 - (u (sitePos ω (base n 3))).1)) =
          ((K : ℝ) - 2) * ((K : ℝ) - 6) * L * A.a11 := by linarith [htele]
      rw [heq, hrew] at htri
      unfold D; linarith
    -- Contradiction for large `K`!
    have hKbig : 6 + (D + 1) / (|A.a11| * L) * 4 < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
    have hK8r : (8 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK8
    have hK_over2 : (K : ℝ) / 2 ≤ (K : ℝ) - 2 := by linarith
    have hD1 : (D + 1) / (|A.a11| * L) * 4 < (K : ℝ) - 6 := by linarith
    have hD2 : (D + 1) * 4 < ((K : ℝ) - 6) * (|A.a11| * L) := by
      have := (div_lt_iff₀ hpos).mp (by linarith : (D + 1) / (|A.a11| * L) < ((K : ℝ) - 6) / 4)
      linarith
    have hmul : (K : ℝ) / 2 * ((D + 1) * 4) < ((K : ℝ) - 2) * (((K : ℝ) - 6) * (|A.a11| * L)) := by
      have hD0 : 0 ≤ D := by unfold D; positivity
      nlinarith
    nlinarith
  have ha22 : A.a22 = 0 := by unfold Mat2.trace at htr0; linarith
  -- Step 2: Prove `A.a12 + A.a21 = 0` by canceling `θU(n, m)` between horizontal and vertical steps!
  have ha12 : A.a12 + A.a21 = 0 := by
    by_contra hne
    have hpos : 0 < |A.a12 + A.a21| * L * hA := mul_pos (mul_pos (abs_pos.mpr hne) L_pos) hA_pos
    have hL3 : L ≤ 3 := by unfold L; linarith [s7_bounds.2]
    have hhB7 : hB ≤ 7 := by
      rw [hB_eq]
      rw [div_le_iff₀ s7_pos]
      nlinarith [s2_bounds.1, s2_bounds.2, s3_bounds.1, s3_bounds.2, s7_bounds.1]
    set Ccomb : ℝ := 3 * 600000 + 7 * 3000
    set D : ℝ := 2 * (3 + 7) * (1 + M) + Ccomb * 10 * C
    obtain ⟨K, hK⟩ := exists_nat_gt (max 8 (6 + (D + 1) / (|A.a12 + A.a21| * L * hA) * 4))
    have hK8 : 8 ≤ K := by
      have : (8 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
      exact_mod_cast le_of_lt this
    -- Pointwise `θ`-cancellation bound at `(n, m)`!
    have hpt : ∀ n m : ℤ,
        |L * ((v (base (n + 1) m)).1 - (v (base n m)).1) +
         blockHeight (ω n) * ((v (base n (m + 1))).2 - (v (base n m)).2)| ≤
        Ccomb * nbhdStretch ω v n m := by
      intro n m
      have hv := (vert_step_bounds hflex n m).1
      have hh := (U_horiz_step_layer0 hflex n m).2
      have hΔle : cellStretch ω v n false m + cellStretch ω v n false (m + 1) +
          cellStretch ω v n false (m + 2) ≤ nbhdStretch ω v n m := by
        unfold nbhdStretch
        have := cellStretch_nonneg hflex
        linarith [this n false (m - 2), this n false (m - 1),
          this n true (m - 2), this n true (m - 1), this n true m,
          this n true (m + 1), this n true (m + 2),
          this (n + 1) false (m - 2), this (n + 1) false (m - 1), this (n + 1) false m,
          this (n + 1) false (m + 1), this (n + 1) false (m + 2),
          this (n + 1) true (m - 2), this (n + 1) true (m - 1), this (n + 1) true m,
          this (n + 1) true (m + 1), this (n + 1) true (m + 2)]
      have hbh_pos : 0 < blockHeight (ω n) := blockHeight_pos (ω n)
      have hbh_le7 : blockHeight (ω n) ≤ 7 := le_trans (blockHeight_le_hB (ω n)) hhB7
      have hre : L * ((v (base (n + 1) m)).1 - (v (base n m)).1) +
          blockHeight (ω n) * ((v (base n (m + 1))).2 - (v (base n m)).2) =
          L * (((v (base (n + 1) m)).1 - (v (base n m)).1) + blockHeight (ω n) * θU ω v n m) +
          blockHeight (ω n) * (((v (base n (m + 1))).2 - (v (base n m)).2) - L * θU ω v n m) := by ring
      rw [hre]
      have t1 := abs_add_le
        (L * (((v (base (n + 1) m)).1 - (v (base n m)).1) + blockHeight (ω n) * θU ω v n m))
        (blockHeight (ω n) * (((v (base n (m + 1))).2 - (v (base n m)).2) - L * θU ω v n m))
      rw [abs_mul, abs_mul, abs_of_pos L_pos, abs_of_pos hbh_pos] at t1
      simp only [vsub, base] at hv hh
      have h1 : L * |(v (base (n + 1) m)).1 - (v (base n m)).1 + blockHeight (ω n) * θU ω v n m| ≤
          3 * (600000 * nbhdStretch ω v n m) := by
        nlinarith [abs_nonneg ((v (base (n + 1) m)).1 - (v (base n m)).1 + blockHeight (ω n) * θU ω v n m),
          nbhdStretch_nonneg hflex n m]
      have h2 : blockHeight (ω n) * |(v (base n (m + 1))).2 - (v (base n m)).2 - L * θU ω v n m| ≤
          7 * (3000 * nbhdStretch ω v n m) := by
        nlinarith [abs_nonneg ((v (base n (m + 1))).2 - (v (base n m)).2 - L * θU ω v n m),
          nbhdStretch_nonneg hflex n m]
      unfold Ccomb; linarith
    -- Sum pointwise bound over `(n, m) ∈ [0, K-2) × [3, K-3)`
    have hsum_abs :
        |∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          (L * ((v (base (n + 1) m)).1 - (v (base n m)).1) +
           blockHeight (ω n) * ((v (base n (m + 1))).2 - (v (base n m)).2))| ≤
        Ccomb * 10 * C * (K : ℝ) := by
      let term : ℤ → ℤ → ℝ := fun n m =>
        L * ((v (base (n + 1) m)).1 - (v (base n m)).1) +
        blockHeight (ω n) * ((v (base n (m + 1))).2 - (v (base n m)).2)
      calc |∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), term n m|
          ≤ ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), |∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), term n m| :=
            Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), |term n m| :=
            Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs ..)
        _ ≤ ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
              (Ccomb * nbhdStretch ω v n m) :=
            Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun m _ => hpt n m))
        _ = Ccomb * ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
              nbhdStretch ω v n m := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; rw [Finset.mul_sum]
        _ ≤ Ccomb * (10 * C * (K : ℝ)) := by
            have hCcomb : 0 ≤ Ccomb := by unfold Ccomb; norm_num
            exact mul_le_mul_of_nonneg_left (hnbhd_sum K hK8) hCcomb
        _ = Ccomb * 10 * C * (K : ℝ) := by ring
    -- Telescope BOTH parts!
    set Yspan : ℝ := blockBaseY ω ((K : ℤ) - 2) - blockBaseY ω 0
    have hYsum : ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), blockHeight (ω n) = Yspan := by
      have h := sum_blockHeight_Ico ω 0 (K - 2)
      have hcast : (0 : ℤ) + ↑(K - 2) = (K : ℤ) - 2 := by omega
      rwa [hcast] at h
    have hcard_m : ((Finset.Ico (3 : ℤ) ((K : ℤ) - 3)).card : ℝ) = (K : ℝ) - 6 := by
      rw [Int.card_Ico]
      have h1 : (((K : ℤ) - 3 - 3).toNat : ℤ) = (K : ℤ) - 3 - 3 := Int.toNat_of_nonneg (by omega)
      have h2 : (((K : ℤ) - 3 - 3).toNat : ℝ) = ((K : ℤ) - 3 - 3 : ℤ) := by exact_mod_cast h1
      push_cast at h2; linarith
    have hcard_n : ((Finset.Ico (0 : ℤ) ((K : ℤ) - 2)).card : ℝ) = (K : ℝ) - 2 := by
      rw [Int.card_Ico]
      have h1 : (((K : ℤ) - 2 - 0).toNat : ℤ) = (K : ℤ) - 2 - 0 := Int.toNat_of_nonneg (by omega)
      have h2 : (((K : ℤ) - 2 - 0).toNat : ℝ) = ((K : ℤ) - 2 - 0 : ℤ) := by exact_mod_cast h1
      push_cast at h2; linarith
    -- Part A: vertical sum telescopes to `L * (K - 6) * Yspan * A.a12 + errA`
    have hteleA :
        ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          L * ((v (base (n + 1) m)).1 - (v (base n m)).1) =
        L * ((K : ℝ) - 6) * Yspan * A.a12 +
        ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          L * ((u (sitePos ω (base ((K : ℤ) - 2) m))).1 - (u (sitePos ω (base 0 m))).1) := by
      rw [Finset.sum_comm]
      have hinner : ∀ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), L * ((v (base (n + 1) m)).1 - (v (base n m)).1) =
          L * Yspan * A.a12 +
          L * ((u (sitePos ω (base ((K : ℤ) - 2) m))).1 - (u (sitePos ω (base 0 m))).1) := by
        intro m _
        rw [← Finset.mul_sum, sum_Ico_telescope (fun n => (v (base n m)).1) 0 ((K : ℤ) - 2) (by omega)]
        unfold v vadd Mat2.mulVec Yspan
        rw [hpos_base, hpos_base]; dsimp only; ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_m]
      ring
    -- Part B: horizontal sum telescopes to `L * (K - 6) * Yspan * A.a21 + errB`
    have hteleB :
        ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          blockHeight (ω n) * ((v (base n (m + 1))).2 - (v (base n m)).2) =
        L * ((K : ℝ) - 6) * Yspan * A.a21 +
        ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2),
          blockHeight (ω n) * ((u (sitePos ω (base n ((K : ℤ) - 3)))).2 - (u (sitePos ω (base n 3))).2) := by
      have hinner : ∀ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2),
          ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
            blockHeight (ω n) * ((v (base n (m + 1))).2 - (v (base n m)).2) =
          blockHeight (ω n) * (((K : ℝ) - 6) * L * A.a21) +
          blockHeight (ω n) * ((u (sitePos ω (base n ((K : ℤ) - 3)))).2 - (u (sitePos ω (base n 3))).2) := by
        intro n _
        rw [← Finset.mul_sum, sum_Ico_telescope (fun m => (v (base n m)).2) 3 ((K : ℤ) - 3) (by omega)]
        unfold v vadd Mat2.mulVec
        rw [hpos_base, hpos_base]; dsimp only; push_cast; ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul, hYsum]; ring
    have herrA :
        |∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          L * ((u (sitePos ω (base ((K : ℤ) - 2) m))).1 - (u (sitePos ω (base 0 m))).1)| ≤
        2 * 3 * (1 + M) * (K : ℝ) := by
      refine le_trans (Finset.abs_sum_le_sum_abs ..) ?_
      have hle : ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          |L * ((u (sitePos ω (base ((K : ℤ) - 2) m))).1 - (u (sitePos ω (base 0 m))).1)| ≤
          ∑ _m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3), (2 * 3 * (1 + M)) := by
        apply Finset.sum_le_sum; intro m _
        rw [abs_mul, abs_of_pos L_pos]
        have h1 := abs_sub (u (sitePos ω (base ((K : ℤ) - 2) m))).1 (u (sitePos ω (base 0 m))).1
        have h2 : |(u (sitePos ω (base ((K : ℤ) - 2) m))).1 - (u (sitePos ω (base 0 m))).1| ≤ 2 * (1 + M) := by
          linarith [(hu_coord (base ((K : ℤ) - 2) m)).1, (hu_coord (base 0 m)).1]
        nlinarith [abs_nonneg ((u (sitePos ω (base ((K : ℤ) - 2) m))).1 - (u (sitePos ω (base 0 m))).1)]
      refine le_trans hle ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard_m]; nlinarith
    have herrB :
        |∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2),
          blockHeight (ω n) * ((u (sitePos ω (base n ((K : ℤ) - 3)))).2 - (u (sitePos ω (base n 3))).2)| ≤
        2 * 7 * (1 + M) * (K : ℝ) := by
      refine le_trans (Finset.abs_sum_le_sum_abs ..) ?_
      have hle : ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2),
          |blockHeight (ω n) * ((u (sitePos ω (base n ((K : ℤ) - 3)))).2 - (u (sitePos ω (base n 3))).2)| ≤
          ∑ _n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), (2 * 7 * (1 + M)) := by
        apply Finset.sum_le_sum; intro n _
        rw [abs_mul, abs_of_pos (blockHeight_pos (ω n))]
        have hbh7 : blockHeight (ω n) ≤ 7 := le_trans (blockHeight_le_hB (ω n)) hhB7
        have h1 := abs_sub (u (sitePos ω (base n ((K : ℤ) - 3)))).2 (u (sitePos ω (base n 3))).2
        have h2 : |(u (sitePos ω (base n ((K : ℤ) - 3)))).2 - (u (sitePos ω (base n 3))).2| ≤ 2 * (1 + M) := by
          linarith [(hu_coord (base n ((K : ℤ) - 3))).2, (hu_coord (base n 3)).2]
        nlinarith [abs_nonneg ((u (sitePos ω (base n ((K : ℤ) - 3)))).2 - (u (sitePos ω (base n 3))).2)]
      refine le_trans hle ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard_n]; nlinarith
    have hY_ge : ((K : ℝ) - 2) * hA ≤ Yspan := by
      have h := blockBaseY_add_nat_ge ω 0 (K - 2)
      have h1 : (0 : ℤ) + ↑(K - 2) = (K : ℤ) - 2 := by omega
      have h2 : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ K)]; norm_num
      rw [h1] at h; rw [← h2]; exact h
    have hsum_split :
        ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          (L * ((v (base (n + 1) m)).1 - (v (base n m)).1) +
           blockHeight (ω n) * ((v (base n (m + 1))).2 - (v (base n m)).2)) =
        L * ((K : ℝ) - 6) * Yspan * (A.a12 + A.a21) +
        ((∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
            L * ((u (sitePos ω (base ((K : ℤ) - 2) m))).1 - (u (sitePos ω (base 0 m))).1)) +
         (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2),
            blockHeight (ω n) * ((u (sitePos ω (base n ((K : ℤ) - 3)))).2 - (u (sitePos ω (base n 3))).2))) := by
      have h1 :
          ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
            (L * ((v (base (n + 1) m)).1 - (v (base n m)).1) +
             blockHeight (ω n) * ((v (base n (m + 1))).2 - (v (base n m)).2)) =
          (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
            L * ((v (base (n + 1) m)).1 - (v (base n m)).1)) +
          (∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
            blockHeight (ω n) * ((v (base n (m + 1))).2 - (v (base n m)).2)) := by
        simp only [Finset.sum_add_distrib]
      rw [h1, hteleA, hteleB]; ring
    have hK8r : (8 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK8
    have hK2 : 0 ≤ (K : ℝ) - 2 := by linarith
    have hK6 : 0 ≤ (K : ℝ) - 6 := by linarith
    have hY0 : 0 ≤ Yspan := le_trans (mul_nonneg hK2 (le_of_lt hA_pos)) hY_ge
    have hmain : ((K : ℝ) - 2) * ((K : ℝ) - 6) * (|A.a12 + A.a21| * L * hA) ≤ D * (K : ℝ) := by
      have hlead : L * ((K : ℝ) - 6) * Yspan * |A.a12 + A.a21| ≤ D * (K : ℝ) := by
        have hrew : |L * ((K : ℝ) - 6) * Yspan * (A.a12 + A.a21)| =
            L * ((K : ℝ) - 6) * Yspan * |A.a12 + A.a21| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos L_pos, abs_of_nonneg hK6, abs_of_nonneg hY0]
        set Sfull := ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2), ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          (L * ((v (base (n + 1) m)).1 - (v (base n m)).1) +
           blockHeight (ω n) * ((v (base n (m + 1))).2 - (v (base n m)).2))
        set SerrA := ∑ m ∈ Finset.Ico (3 : ℤ) ((K : ℤ) - 3),
          L * ((u (sitePos ω (base ((K : ℤ) - 2) m))).1 - (u (sitePos ω (base 0 m))).1)
        set SerrB := ∑ n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) - 2),
          blockHeight (ω n) * ((u (sitePos ω (base n ((K : ℤ) - 3)))).2 - (u (sitePos ω (base n 3))).2)
        have heq : L * ((K : ℝ) - 6) * Yspan * (A.a12 + A.a21) = Sfull - (SerrA + SerrB) := by
          linarith [hsum_split]
        have t1 := abs_sub Sfull (SerrA + SerrB)
        have t2 := abs_add_le SerrA SerrB
        rw [← heq, hrew] at t1
        unfold D; linarith
      have hmul_le : ((K : ℝ) - 2) * ((K : ℝ) - 6) * (|A.a12 + A.a21| * L * hA) ≤
          L * ((K : ℝ) - 6) * Yspan * |A.a12 + A.a21| := by
        have h0 : 0 ≤ L * ((K : ℝ) - 6) * |A.a12 + A.a21| :=
          mul_nonneg (mul_nonneg (le_of_lt L_pos) hK6) (abs_nonneg _)
        have := mul_le_mul_of_nonneg_left hY_ge h0
        linarith
      linarith
    have hKbig : 6 + (D + 1) / (|A.a12 + A.a21| * L * hA) * 4 < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
    have hD2 : (D + 1) * 4 < ((K : ℝ) - 6) * (|A.a12 + A.a21| * L * hA) := by
      have := (div_lt_iff₀ hpos).mp (by linarith : (D + 1) / (|A.a12 + A.a21| * L * hA) < ((K : ℝ) - 6) / 4)
      linarith
    have hD0 : 0 ≤ D := by unfold D Ccomb; positivity
    have hK_over2 : (K : ℝ) / 2 ≤ (K : ℝ) - 2 := by linarith
    have hmul : (K : ℝ) / 2 * ((D + 1) * 4) < ((K : ℝ) - 2) * (((K : ℝ) - 6) * (|A.a12 + A.a21| * L * hA)) :=
      mul_lt_mul' hK_over2 hD2 (by positivity) (by linarith)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith only [hK8r]
    have hbig : D * (K : ℝ) < (K : ℝ) / 2 * ((D + 1) * 4) := by
      have h1 : D < 2 * (D + 1) := by linarith only [hD0]
      have h2 := mul_lt_mul_of_pos_right h1 hK_pos
      linarith only [h2]
    linarith only [hmain, hmul, hbig]
  exact ⟨ha11, ha22, ha12⟩

/-- **Strict jamming** (local + collective + global macroscopic) of `Sigma7Packing ω` for every
slab sequence `ω : ℤ → Bool`. -/
theorem sigma7_strictlyJammed (ω : ℤ → Bool) : IsStrictlyJammed (Sigma7Packing ω) :=
  ⟨sigma7_locallyJammed ω, sigma7_collectivelyJammed ω, sigma7_globallyStrictlyJammed ω⟩

/-- **Smooth ($C^1$) curve corollary**: any $C^1$ hard-sphere deformation curve `γ(t, p)` of
`Sigma7Packing ω` with initial velocity `γ'(0, p) = A p + u(p)` (`tr(A) ≤ 0`, `u` bounded) must
have skew-symmetric macroscopic strain `A` (`A + Aᵀ = 0`). -/
theorem sigma7_strictlyJammed_of_curve (ω : ℤ → Bool) (A : Mat2) (u : Vec2 → Vec2) (M : ℝ)
    (γ : ℝ → Vec2 → Vec2)
    (htr : A.trace ≤ 0)
    (hu : ∀ p ∈ Sigma7Packing ω, normSq (u p) ≤ M)
    (h0 : ∀ p ∈ Sigma7Packing ω, γ 0 p = p)
    (hderiv : ∀ p ∈ Sigma7Packing ω,
      HasDerivAt (fun t => (γ t p).1) (vadd (A.mulVec p) (u p)).1 0 ∧
      HasDerivAt (fun t => (γ t p).2) (vadd (A.mulVec p) (u p)).2 0)
    (hpack : ∀ t ≥ 0, ∀ p ∈ Sigma7Packing ω, ∀ q ∈ Sigma7Packing ω, p ≠ q →
      1 ≤ distSq (γ t p) (γ t q)) :
    A.isSkewSymm :=
  sigma7_globallyStrictlyJammed ω A u M htr hu
    (hasDerivAt_flex_of_packing_curve h0 hderiv hpack)

end TorquatoStillinger
