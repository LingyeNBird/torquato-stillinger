module

public import TorquatoStillinger.Packing

@[expose] public section


/-!
# Exact Strictly Positive Isotropic Equilibrium Self-Stress on `Sigma7Packing ω`

For **every** binary slab sequence `ω : ℤ → Bool`, we construct an explicit closed-form
equilibrium self-stress `w(e) ∈ ℚ(√2)` on the contact network of `Sigma7Packing ω`:
1. Every active edge weight satisfies `1 / 2 ≤ w(e) ≤ 7 √2 / 4` (uniformly strictly positive
   and bounded);
2. Exact force equilibrium holds at every single sphere center `i : Site ω`;
3. On every single block cell `(n, m)` (whether Block A with `H = 6` or Block B with `H = 9`),
   the macroscopic stress tensor is **exactly isotropic**:
   `∑_{e ∈ cell(n,m)} w(e) ⟨e, A e⟩ = √3 · Area(n) · tr(A)`.
-/

namespace TorquatoStillinger

/-! ### Closed-Form Edge Weights in `ℚ(√2)` -/

/-- Grain-boundary contact weight `w_b = (7/4) √2 ≈ 2.474874`. -/
noncomputable def wBnd : ℝ := 7 * s2 / 4

/-- Internal upward bond weight `wInt b k d` for a slab of block type `b` (`false` = `H=6`,
`true` = `H=9`), starting at layer `k` with layer jump `d ∈ {1, 2, 3}`. -/
noncomputable def wInt : Bool → ℕ → ℕ → ℝ
  -- Block B (H = 9): all 21 internal edges have weights in [1/2, 1 + 3√2/4]
  | true, 0, 1 => 1 + 3 * s2 / 4
  | true, 0, 2 => 3 / 2
  | true, 0, 3 => 1 - s2 / 4
  | true, 1, 1 => 3 / 2 + s2 / 4
  | true, 1, 2 => 1 + s2 / 4
  | true, 1, 3 => 3 / 2
  | true, 2, 1 => 1 / 2 + s2 / 4
  | true, 2, 2 => 1 / 2
  | true, 2, 3 => 1
  | true, 3, 1 => 1 / 2
  | true, 3, 2 => 1
  | true, 3, 3 => 1
  | true, 4, 1 => 1 / 2
  | true, 4, 2 => 1 / 2
  | true, 4, 3 => 3 / 2
  | true, 5, 1 => 1 / 2 + s2 / 4
  | true, 5, 2 => 1 + s2 / 4
  | true, 5, 3 => 1 - s2 / 4
  | true, 6, 1 => 3 / 2 + s2 / 4
  | true, 6, 2 => 3 / 2
  | true, 7, 1 => 1 + 3 * s2 / 4
  -- Block A (H = 6): all 12 internal edges have weights in [1 - √2/4, 1 + 3√2/4]
  | false, 0, 1 => 1 + 3 * s2 / 4
  | false, 0, 2 => 3 / 2
  | false, 0, 3 => 1 - s2 / 4
  | false, 1, 1 => 1 + s2 / 4
  | false, 1, 2 => 1 / 2 + s2 / 4
  | false, 1, 3 => 2
  | false, 2, 1 => s2 / 2
  | false, 2, 2 => 1 / 2 + s2 / 4
  | false, 2, 3 => 1 - s2 / 4
  | false, 3, 1 => 1 + s2 / 4
  | false, 3, 2 => 3 / 2
  | false, 4, 1 => 1 + 3 * s2 / 4
  | _, _, _ => 0

lemma wBnd_bounds : (1 : ℝ) / 2 ≤ wBnd ∧ wBnd ≤ 7 * s2 / 4 := by
  unfold wBnd
  have ⟨h1, _⟩ := s2_bounds
  constructor <;> linarith

lemma wInt_bounds (b : Bool) (k d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3) (hk : k + d < blockH b) :
    (1 : ℝ) / 2 ≤ wInt b k d ∧ wInt b k d ≤ 7 * s2 / 4 := by
  have ⟨h1, h2⟩ := s2_bounds
  cases b
  · simp only [blockH, Bool.false_eq_true, ↓reduceIte] at hk
    rcases hd with rfl | rfl | rfl <;>
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;>
        (try omega) <;> norm_num [wInt] <;> (try constructor) <;> linarith
  · simp only [blockH, ↓reduceIte] at hk
    rcases hd with rfl | rfl | rfl <;>
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try omega) <;> norm_num [wInt] <;> (try constructor) <;> linarith

/-! ### Explicit Upward and Downward Contact Lists at Every Site -/

/-- All upward contact neighbors `(j, w_ij)` originating at site `i : Site ω`. -/
noncomputable def upContacts (ω : ℤ → Bool) (i : Site ω) : List (Site ω × ℝ) :=
  let b := ω i.blk
  let H := blockH (ω i.blk)
  let k := i.layer
  let m := i.horz
  if i.isD then
    (if h1 : k + 1 < H then [(⟨i.blk, true, k + 1, h1, m⟩, wInt b k 1)] else []) ++
    (if h2 : k + 2 < H then [(⟨i.blk, true, k + 2, h2, m - 1⟩, wInt b k 2)] else []) ++
    (if h3 : k + 3 < H then [(⟨i.blk, true, k + 3, h3, m - 1⟩, wInt b k 3)] else []) ++
    (if k = H - 2 then
      [(⟨i.blk + 1, false, 0, by have := blockH_ge_six (ω (i.blk + 1)); omega, m⟩, wBnd)]
     else []) ++
    (if k = H - 1 then
      [(⟨i.blk + 1, false, 1, by have := blockH_ge_six (ω (i.blk + 1)); omega, m + 1⟩, wBnd)]
     else [])
  else
    (if h1 : k + 1 < H then [(⟨i.blk, false, k + 1, h1, m⟩, wInt b k 1)] else []) ++
    (if h2 : k + 2 < H then [(⟨i.blk, false, k + 2, h2, m + 1⟩, wInt b k 2)] else []) ++
    (if h3 : k + 3 < H then [(⟨i.blk, false, k + 3, h3, m + 1⟩, wInt b k 3)] else []) ++
    (if k = H - 2 then
      [(⟨i.blk, true, 0, by have := blockH_ge_six (ω i.blk); omega, m⟩, wBnd)]
     else []) ++
    (if k = H - 1 then
      [(⟨i.blk, true, 1, by have := blockH_ge_six (ω i.blk); omega, m - 1⟩, wBnd)]
     else [])

/-- All downward contact neighbors `(j, w_ij)` arriving at site `i : Site ω`. -/
noncomputable def downContacts (ω : ℤ → Bool) (i : Site ω) : List (Site ω × ℝ) :=
  let b := ω i.blk
  let H := blockH (ω i.blk)
  let k := i.layer
  let m := i.horz
  if i.isD then
    (if h1 : 1 ≤ k then [(⟨i.blk, true, k - 1, by have := i.hlayer; omega, m⟩, wInt b (k - 1) 1)] else []) ++
    (if h2 : 2 ≤ k then [(⟨i.blk, true, k - 2, by have := i.hlayer; omega, m + 1⟩, wInt b (k - 2) 2)] else []) ++
    (if h3 : 3 ≤ k then [(⟨i.blk, true, k - 3, by have := i.hlayer; omega, m + 1⟩, wInt b (k - 3) 3)] else []) ++
    (if k = 0 then
      [(⟨i.blk, false, H - 2, by have := blockH_ge_six (ω i.blk); omega, m⟩, wBnd)]
     else []) ++
    (if k = 1 then
      [(⟨i.blk, false, H - 1, by have := blockH_ge_six (ω i.blk); omega, m + 1⟩, wBnd)]
     else [])
  else
    (if h1 : 1 ≤ k then [(⟨i.blk, false, k - 1, by have := i.hlayer; omega, m⟩, wInt b (k - 1) 1)] else []) ++
    (if h2 : 2 ≤ k then [(⟨i.blk, false, k - 2, by have := i.hlayer; omega, m - 1⟩, wInt b (k - 2) 2)] else []) ++
    (if h3 : 3 ≤ k then [(⟨i.blk, false, k - 3, by have := i.hlayer; omega, m - 1⟩, wInt b (k - 3) 3)] else []) ++
    (if k = 0 then
      [(⟨i.blk - 1, true, blockH (ω (i.blk - 1)) - 2, by have := blockH_ge_six (ω (i.blk - 1)); omega, m⟩, wBnd)]
     else []) ++
    (if k = 1 then
      [(⟨i.blk - 1, true, blockH (ω (i.blk - 1)) - 1, by have := blockH_ge_six (ω (i.blk - 1)); omega, m - 1⟩, wBnd)]
     else [])

/-- All incident contact neighbors `(j, w_ij)` at site `i`. -/
noncomputable def incidentContacts (ω : ℤ → Bool) (i : Site ω) : List (Site ω × ℝ) :=
  upContacts ω i ++ downContacts ω i

/-! ### Contacts, Weight Positivity, and Symmetry -/

lemma mem_upContacts_isContact {ω : ℤ → Bool} {i j : Site ω} {w : ℝ}
    (h : (j, w) ∈ upContacts ω i) :
    IsContact (Sigma7Packing ω) (sitePos ω i) (sitePos ω j) ∧
    (1 : ℝ) / 2 ≤ w ∧ w ≤ 7 * s2 / 4 := by
  unfold upContacts at h
  rcases i with ⟨n, isD, k, hk, m⟩
  dsimp only at h
  cases isD
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
    rcases h with ((((h1 | h2) | h3) | h4) | h5)
    · split_ifs at h1 with hk1
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        exact ⟨isContact_U_b1 ω n k hk1 m, wInt_bounds (ω n) k 1 (Or.inl rfl) hk1⟩
      · simp at h1
    · split_ifs at h2 with hk2
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨isContact_U_b2 ω n k hk2 m, wInt_bounds (ω n) k 2 (Or.inr (Or.inl rfl)) hk2⟩
      · simp at h2
    · split_ifs at h3 with hk3
      · simp only [List.mem_singleton, Prod.mk.injEq] at h3
        rcases h3 with ⟨rfl, rfl⟩
        exact ⟨isContact_U_b3 ω n k hk3 m, wInt_bounds (ω n) k 3 (Or.inr (Or.inr rfl)) hk3⟩
      · simp at h3
    · split_ifs at h4 with hk4
      · simp only [List.mem_singleton, Prod.mk.injEq] at h4
        rcases h4 with ⟨rfl, rfl⟩
        subst hk4
        exact ⟨isContact_UD_cPlus ω n m, wBnd_bounds⟩
      · simp at h4
    · split_ifs at h5 with hk5
      · simp only [List.mem_singleton, Prod.mk.injEq] at h5
        rcases h5 with ⟨rfl, rfl⟩
        subst hk5
        exact ⟨isContact_UD_cMinus ω n m, wBnd_bounds⟩
      · simp at h5
  · simp only [↓reduceIte, List.mem_append] at h
    rcases h with ((((h1 | h2) | h3) | h4) | h5)
    · split_ifs at h1 with hk1
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        exact ⟨isContact_D_b1 ω n k hk1 m, wInt_bounds (ω n) k 1 (Or.inl rfl) hk1⟩
      · simp at h1
    · split_ifs at h2 with hk2
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨isContact_D_b2 ω n k hk2 m, wInt_bounds (ω n) k 2 (Or.inr (Or.inl rfl)) hk2⟩
      · simp at h2
    · split_ifs at h3 with hk3
      · simp only [List.mem_singleton, Prod.mk.injEq] at h3
        rcases h3 with ⟨rfl, rfl⟩
        exact ⟨isContact_D_b3 ω n k hk3 m, wInt_bounds (ω n) k 3 (Or.inr (Or.inr rfl)) hk3⟩
      · simp at h3
    · split_ifs at h4 with hk4
      · simp only [List.mem_singleton, Prod.mk.injEq] at h4
        rcases h4 with ⟨rfl, rfl⟩
        subst hk4
        exact ⟨isContact_DU_cMinus ω n m, wBnd_bounds⟩
      · simp at h4
    · split_ifs at h5 with hk5
      · simp only [List.mem_singleton, Prod.mk.injEq] at h5
        rcases h5 with ⟨rfl, rfl⟩
        subst hk5
        exact ⟨isContact_DU_cPlus ω n m, wBnd_bounds⟩
      · simp at h5

private lemma hdmem_list {α : Type*} (p : Prop) [Decidable p] (a : p → α) (x : α) :
    x ∈ (if h : p then [a h] else []) ↔ ∃ h : p, x = a h := by
  split_ifs with h <;> simp [h]

private lemma hmem_list {α : Type*} (p : Prop) [Decidable p] (a : α) (x : α) :
    x ∈ (if p then [a] else []) ↔ p ∧ x = a := by
  split_ifs with h <;> simp [h]

private lemma map_sum_dite {α : Type*} (p : Prop) [Decidable p] (a : p → α) (f : α → ℝ) :
    ((if h : p then [a h] else []).map f).sum = if h : p then f (a h) else 0 := by
  split_ifs <;> simp

private lemma map_sum_ite {α : Type*} (p : Prop) [Decidable p] (a : α) (f : α → ℝ) :
    ((if p then [a] else []).map f).sum = if p then f a else 0 := by
  split_ifs <;> simp

/-- Exact duality between `upContacts` and `downContacts`: `(j, w) ∈ upContacts ω i`
if and only if `(i, w) ∈ downContacts ω j`. -/
lemma mem_upContacts_iff_mem_downContacts (ω : ℤ → Bool) (i j : Site ω) (w : ℝ) :
    (j, w) ∈ upContacts ω i ↔ (i, w) ∈ downContacts ω j := by
  rcases i with ⟨ni, isDi, ki, hki, mi⟩
  rcases j with ⟨nj, isDj, kj, hkj, mj⟩
  unfold upContacts downContacts
  dsimp only
  cases isDi <;> cases isDj <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, List.mem_append, hdmem_list, hmem_list,
      Prod.mk.injEq, Site.mk.injEq, and_true, true_and, and_false, false_and, exists_false, or_false, false_or]
  · -- U -> U
    constructor
    · rintro ((⟨hc, ⟨h1, h3, h4⟩, hw⟩ | ⟨hc, ⟨h1, h3, h4⟩, hw⟩) | ⟨hc, ⟨h1, h3, h4⟩, hw⟩)
      · left; left; exact ⟨by omega, ⟨h1.symm, by omega, h4.symm⟩, by rw [hw, h1, h3]; simp⟩
      · left; right; exact ⟨by omega, ⟨h1.symm, by omega, by omega⟩, by rw [hw, h1, h3]; simp⟩
      · right; exact ⟨by omega, ⟨h1.symm, by omega, by omega⟩, by rw [hw, h1, h3]; simp⟩
    · rintro ((⟨hc, ⟨h1, h3, h4⟩, hw⟩ | ⟨hc, ⟨h1, h3, h4⟩, hw⟩) | ⟨hc, ⟨h1, h3, h4⟩, hw⟩)
      · left; left; exact ⟨by rw [h1]; omega, ⟨h1.symm, by omega, h4.symm⟩, by rw [hw, h1, h3]⟩
      · left; right; exact ⟨by rw [h1]; omega, ⟨h1.symm, by omega, by omega⟩, by rw [hw, h1, h3]⟩
      · right; exact ⟨by rw [h1]; omega, ⟨h1.symm, by omega, by omega⟩, by rw [hw, h1, h3]⟩
  · -- U -> D (same block)
    constructor
    · rintro (⟨hc, ⟨h1, h3, h4⟩, hw⟩ | ⟨hc, ⟨h1, h3, h4⟩, hw⟩)
      · left; exact ⟨h3, ⟨h1.symm, by rw [h1]; exact hc, h4.symm⟩, hw⟩
      · right; exact ⟨h3, ⟨h1.symm, by rw [h1]; exact hc, by omega⟩, hw⟩
    · rintro (⟨hc, ⟨h1, h3, h4⟩, hw⟩ | ⟨hc, ⟨h1, h3, h4⟩, hw⟩)
      · left; exact ⟨by rw [h1]; exact h3, ⟨h1.symm, hc, h4.symm⟩, hw⟩
      · right; exact ⟨by rw [h1]; exact h3, ⟨h1.symm, hc, by omega⟩, hw⟩
  · -- D -> U (nj = ni + 1)
    constructor
    · rintro (⟨hc, ⟨h1, h3, h4⟩, hw⟩ | ⟨hc, ⟨h1, h3, h4⟩, hw⟩)
      · left; exact ⟨h3, ⟨by omega, by rw [show nj - 1 = ni by omega]; exact hc, h4.symm⟩, hw⟩
      · right; exact ⟨h3, ⟨by omega, by rw [show nj - 1 = ni by omega]; exact hc, by omega⟩, hw⟩
    · rintro (⟨hc, ⟨h1, h3, h4⟩, hw⟩ | ⟨hc, ⟨h1, h3, h4⟩, hw⟩)
      · left; exact ⟨by rw [show ni = nj - 1 by omega]; exact h3, ⟨by omega, hc, h4.symm⟩, hw⟩
      · right; exact ⟨by rw [show ni = nj - 1 by omega]; exact h3, ⟨by omega, hc, by omega⟩, hw⟩
  · -- D -> D
    constructor
    · rintro ((⟨hc, ⟨h1, h3, h4⟩, hw⟩ | ⟨hc, ⟨h1, h3, h4⟩, hw⟩) | ⟨hc, ⟨h1, h3, h4⟩, hw⟩)
      · left; left; exact ⟨by omega, ⟨h1.symm, by omega, h4.symm⟩, by rw [hw, h1, h3]; simp⟩
      · left; right; exact ⟨by omega, ⟨h1.symm, by omega, by omega⟩, by rw [hw, h1, h3]; simp⟩
      · right; exact ⟨by omega, ⟨h1.symm, by omega, by omega⟩, by rw [hw, h1, h3]; simp⟩
    · rintro ((⟨hc, ⟨h1, h3, h4⟩, hw⟩ | ⟨hc, ⟨h1, h3, h4⟩, hw⟩) | ⟨hc, ⟨h1, h3, h4⟩, hw⟩)
      · left; left; exact ⟨by rw [h1]; omega, ⟨h1.symm, by omega, h4.symm⟩, by rw [hw, h1, h3]⟩
      · left; right; exact ⟨by rw [h1]; omega, ⟨h1.symm, by omega, by omega⟩, by rw [hw, h1, h3]⟩
      · right; exact ⟨by rw [h1]; omega, ⟨h1.symm, by omega, by omega⟩, by rw [hw, h1, h3]⟩

lemma mem_downContacts_isContact {ω : ℤ → Bool} {i j : Site ω} {w : ℝ}
    (h : (j, w) ∈ downContacts ω i) :
    IsContact (Sigma7Packing ω) (sitePos ω i) (sitePos ω j) ∧
    (1 : ℝ) / 2 ≤ w ∧ w ≤ 7 * s2 / 4 := by
  have hup := (mem_upContacts_iff_mem_downContacts ω j i w).mpr h
  rcases mem_upContacts_isContact hup with ⟨⟨hj, hi, hdist⟩, hlo, hhi⟩
  exact ⟨⟨hi, hj, by rw [distSq_symm]; exact hdist⟩, hlo, hhi⟩

/-- Upward contacts have distinct target sites (no duplicate entries in `upContacts ω i`). -/
lemma upContacts_nodup (ω : ℤ → Bool) (i : Site ω) : (upContacts ω i).Nodup := by
  rcases i with ⟨n, isD, k, hk, m⟩
  unfold upContacts
  dsimp only
  cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (repeat' split_ifs) <;> simp

/-- Downward contacts have distinct target sites. -/
lemma downContacts_nodup (ω : ℤ → Bool) (i : Site ω) : (downContacts ω i).Nodup := by
  rcases i with ⟨n, isD, k, hk, m⟩
  unfold downContacts
  dsimp only
  cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (repeat' split_ifs) <;> simp <;> (try omega)

/-! ### Exact Force Equilibrium at Every Site `i : Site ω` -/

/-- Net force vector exerted on site `i` by all its incident contacts:
`∑_{(j, w) ∈ incidentContacts ω i} w * (pos(j) - pos(i))`. -/
noncomputable def netForce (ω : ℤ → Bool) (i : Site ω) : Vec2 :=
  ((incidentContacts ω i).map (fun p => p.2 * ((sitePos ω p.1).1 - (sitePos ω i).1)) |>.sum,
   (incidentContacts ω i).map (fun p => p.2 * ((sitePos ω p.1).2 - (sitePos ω i).2)) |>.sum)

/-- Helper: force contribution of a single directed edge `(i → j)` with `vsub (pos j) (pos i) = e`. -/
private lemma force_term_eq {ω : ℤ → Bool} {i j : Site ω} {e : Vec2}
    (h : vsub (sitePos ω j) (sitePos ω i) = e) :
    ((sitePos ω j).1 - (sitePos ω i).1 = e.1) ∧ ((sitePos ω j).2 - (sitePos ω i).2 = e.2) := by
  unfold vsub at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private lemma force_term_neg {ω : ℤ → Bool} {i j : Site ω} {e : Vec2}
    (h : vsub (sitePos ω i) (sitePos ω j) = e) :
    ((sitePos ω j).1 - (sitePos ω i).1 = -e.1) ∧ ((sitePos ω j).2 - (sitePos ω i).2 = -e.2) := by
  have ⟨h1, h2⟩ := force_term_eq h
  exact ⟨by linarith, by linarith⟩

/-- Algebraic equilibrium check for a `U`-slab layer `k < blockH b` (with `b = false` or `true`). -/
private lemma equilibrium_U_layer (b : Bool) (k : ℕ) (hk : k < blockH b) :
    let H := blockH b
    let fx :=
      (if k + 1 < H then wInt b k 1 * b1U.1 else 0) +
      (if k + 2 < H then wInt b k 2 * b2U.1 else 0) +
      (if k + 3 < H then wInt b k 3 * b3U.1 else 0) +
      (if k = H - 2 then wBnd * cPlus.1 else 0) +
      (if k = H - 1 then wBnd * cMinus.1 else 0) +
      (if 1 ≤ k then wInt b (k - 1) 1 * (-b1U.1) else 0) +
      (if 2 ≤ k then wInt b (k - 2) 2 * (-b2U.1) else 0) +
      (if 3 ≤ k then wInt b (k - 3) 3 * (-b3U.1) else 0) +
      (if k = 0 then wBnd * (-cMinus.1) else 0) +
      (if k = 1 then wBnd * (-cPlus.1) else 0)
    let fy :=
      (if k + 1 < H then wInt b k 1 * b1U.2 else 0) +
      (if k + 2 < H then wInt b k 2 * b2U.2 else 0) +
      (if k + 3 < H then wInt b k 3 * b3U.2 else 0) +
      (if k = H - 2 then wBnd * cPlus.2 else 0) +
      (if k = H - 1 then wBnd * cMinus.2 else 0) +
      (if 1 ≤ k then wInt b (k - 1) 1 * (-b1U.2) else 0) +
      (if 2 ≤ k then wInt b (k - 2) 2 * (-b2U.2) else 0) +
      (if 3 ≤ k then wInt b (k - 3) 3 * (-b3U.2) else 0) +
      (if k = 0 then wBnd * (-cMinus.2) else 0) +
      (if k = 1 then wBnd * (-cPlus.2) else 0)
    fx = 0 ∧ fy = 0 := by
  have hs7 := s7_ne_zero
  have h26 : s2 * s6 = 2 * s3 := by
    calc s2 * s6 = s2 * (s2 * s3) := by rw [← s2_mul_s3]
      _ = s2 ^ 2 * s3 := by ring
      _ = 2 * s3 := by rw [s2_sq]
  cases b
  · simp only [blockH, Bool.false_eq_true, ↓reduceIte] at hk ⊢
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · norm_num [wInt, wBnd, b1U, b2U, b3U, cPlus, cMinus]
      constructor <;> (field_simp [hs7]; nlinarith [s2_sq, s2_mul_s3, h26])
  · simp only [blockH, ↓reduceIte] at hk ⊢
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · norm_num [wInt, wBnd, b1U, b2U, b3U, cPlus, cMinus]
      constructor <;> (field_simp [hs7]; nlinarith [s2_sq, s2_mul_s3, h26])

/-- Exact force equilibrium at **every** sphere center `i : Site ω`. -/
theorem equilibrium_at_site (ω : ℤ → Bool) (i : Site ω) :
    netForce ω i = (0, 0) := by
  rcases i with ⟨n, isD, k, hk, m⟩
  set b := ω n
  set H := blockH b
  have hH6 : 6 ≤ H := blockH_ge_six b
  have heq := equilibrium_U_layer b k hk
  unfold netForce incidentContacts upContacts downContacts
  cases isD
  · -- U-slab site
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.sum_append]
    ext
    · dsimp only
      simp only [map_sum_dite, map_sum_ite]
      -- Substitute exact x-displacements along all 10 contact types
      have hu1 : (if h1 : k + 1 < H then wInt b k 1 * ((sitePos ω ⟨n, false, k + 1, h1, m⟩).1 - (sitePos ω ⟨n, false, k, hk, m⟩).1) else 0) =
          if k + 1 < H then wInt b k 1 * b1U.1 else 0 := by
        split_ifs with h1
        · rw [(force_term_eq (sitePos_U_b1 ω n k h1 m)).1]
        · rfl
      have hu2 : (if h2 : k + 2 < H then wInt b k 2 * ((sitePos ω ⟨n, false, k + 2, h2, m + 1⟩).1 - (sitePos ω ⟨n, false, k, hk, m⟩).1) else 0) =
          if k + 2 < H then wInt b k 2 * b2U.1 else 0 := by
        split_ifs with h2
        · rw [(force_term_eq (sitePos_U_b2 ω n k h2 m)).1]
        · rfl
      have hu3 : (if h3 : k + 3 < H then wInt b k 3 * ((sitePos ω ⟨n, false, k + 3, h3, m + 1⟩).1 - (sitePos ω ⟨n, false, k, hk, m⟩).1) else 0) =
          if k + 3 < H then wInt b k 3 * b3U.1 else 0 := by
        split_ifs with h3
        · rw [(force_term_eq (sitePos_U_b3 ω n k h3 m)).1]
        · rfl
      have hu4 : (if k = H - 2 then wBnd * ((sitePos ω ⟨n, true, 0, by have := blockH_ge_six (ω n); omega, m⟩).1 - (sitePos ω ⟨n, false, k, hk, m⟩).1) else 0) =
          if k = H - 2 then wBnd * cPlus.1 else 0 := by
        split_ifs with h4
        · subst h4; rw [(force_term_eq (sitePos_UD_cPlus ω n m)).1]
        · rfl
      have hu5 : (if k = H - 1 then wBnd * ((sitePos ω ⟨n, true, 1, by have := blockH_ge_six (ω n); omega, m - 1⟩).1 - (sitePos ω ⟨n, false, k, hk, m⟩).1) else 0) =
          if k = H - 1 then wBnd * cMinus.1 else 0 := by
        split_ifs with h5
        · subst h5; rw [(force_term_eq (sitePos_UD_cMinus ω n m)).1]
        · rfl
      have hd1 : (if h1 : 1 ≤ k then wInt b (k - 1) 1 * ((sitePos ω ⟨n, false, k - 1, by omega, m⟩).1 - (sitePos ω ⟨n, false, k, hk, m⟩).1) else 0) =
          if 1 ≤ k then wInt b (k - 1) 1 * (-b1U.1) else 0 := by
        split_ifs with h1
        · have hk' : (k - 1) + 1 = k := by omega
          have hstep := sitePos_U_b1 ω n (k - 1) (by omega) m
          have heq_site : (⟨n, false, (k - 1) + 1, by omega, m⟩ : Site ω) = ⟨n, false, k, hk, m⟩ := by
            congr 1
          rw [heq_site] at hstep
          rw [(force_term_neg hstep).1]
        · rfl
      have hd2 : (if h2 : 2 ≤ k then wInt b (k - 2) 2 * ((sitePos ω ⟨n, false, k - 2, by omega, m - 1⟩).1 - (sitePos ω ⟨n, false, k, hk, m⟩).1) else 0) =
          if 2 ≤ k then wInt b (k - 2) 2 * (-b2U.1) else 0 := by
        split_ifs with h2
        · have hstep := sitePos_U_b2 ω n (k - 2) (by omega) (m - 1)
          have heq_site : (⟨n, false, (k - 2) + 2, by omega, (m - 1) + 1⟩ : Site ω) = ⟨n, false, k, hk, m⟩ := by
            congr 1 <;> omega
          rw [heq_site] at hstep
          rw [(force_term_neg hstep).1]
        · rfl
      have hd3 : (if h3 : 3 ≤ k then wInt b (k - 3) 3 * ((sitePos ω ⟨n, false, k - 3, by omega, m - 1⟩).1 - (sitePos ω ⟨n, false, k, hk, m⟩).1) else 0) =
          if 3 ≤ k then wInt b (k - 3) 3 * (-b3U.1) else 0 := by
        split_ifs with h3
        · have hstep := sitePos_U_b3 ω n (k - 3) (by omega) (m - 1)
          have heq_site : (⟨n, false, (k - 3) + 3, by omega, (m - 1) + 1⟩ : Site ω) = ⟨n, false, k, hk, m⟩ := by
            congr 1 <;> omega
          rw [heq_site] at hstep
          rw [(force_term_neg hstep).1]
        · rfl
      have hd4 : (if k = 0 then wBnd * ((sitePos ω ⟨n - 1, true, blockH (ω (n - 1)) - 2, by have := blockH_ge_six (ω (n - 1)); omega, m⟩).1 - (sitePos ω ⟨n, false, k, hk, m⟩).1) else 0) =
          if k = 0 then wBnd * (-cMinus.1) else 0 := by
        split_ifs with h4
        · subst h4
          have hstep := sitePos_DU_cMinus ω (n - 1) m
          have heq_site : (⟨(n - 1) + 1, false, 0, by have := blockH_ge_six (ω ((n - 1) + 1)); omega, m⟩ : Site ω) =
              ⟨n, false, 0, hk, m⟩ := by
            congr 1 <;> omega
          rw [heq_site] at hstep
          rw [(force_term_neg hstep).1]
        · rfl
      have hd5 : (if k = 1 then wBnd * ((sitePos ω ⟨n - 1, true, blockH (ω (n - 1)) - 1, by have := blockH_ge_six (ω (n - 1)); omega, m - 1⟩).1 - (sitePos ω ⟨n, false, k, hk, m⟩).1) else 0) =
          if k = 1 then wBnd * (-cPlus.1) else 0 := by
        split_ifs with h5
        · subst h5
          have hstep := sitePos_DU_cPlus ω (n - 1) (m - 1)
          have heq_site : (⟨(n - 1) + 1, false, 1, by have := blockH_ge_six (ω ((n - 1) + 1)); omega, (m - 1) + 1⟩ : Site ω) =
              ⟨n, false, 1, hk, m⟩ := by
            congr 1 <;> omega
          rw [heq_site] at hstep
          rw [(force_term_neg hstep).1]
        · rfl
      dsimp only [b, H] at hu1 hu2 hu3 hu4 hu5 hd1 hd2 hd3 hd4 hd5 heq ⊢
      linarith [heq.1]
    · dsimp only
      simp only [map_sum_dite, map_sum_ite]
      have hu1 : (if h1 : k + 1 < H then wInt b k 1 * ((sitePos ω ⟨n, false, k + 1, h1, m⟩).2 - (sitePos ω ⟨n, false, k, hk, m⟩).2) else 0) =
          if k + 1 < H then wInt b k 1 * b1U.2 else 0 := by
        split_ifs with h1
        · rw [(force_term_eq (sitePos_U_b1 ω n k h1 m)).2]
        · rfl
      have hu2 : (if h2 : k + 2 < H then wInt b k 2 * ((sitePos ω ⟨n, false, k + 2, h2, m + 1⟩).2 - (sitePos ω ⟨n, false, k, hk, m⟩).2) else 0) =
          if k + 2 < H then wInt b k 2 * b2U.2 else 0 := by
        split_ifs with h2
        · rw [(force_term_eq (sitePos_U_b2 ω n k h2 m)).2]
        · rfl
      have hu3 : (if h3 : k + 3 < H then wInt b k 3 * ((sitePos ω ⟨n, false, k + 3, h3, m + 1⟩).2 - (sitePos ω ⟨n, false, k, hk, m⟩).2) else 0) =
          if k + 3 < H then wInt b k 3 * b3U.2 else 0 := by
        split_ifs with h3
        · rw [(force_term_eq (sitePos_U_b3 ω n k h3 m)).2]
        · rfl
      have hu4 : (if k = H - 2 then wBnd * ((sitePos ω ⟨n, true, 0, by have := blockH_ge_six (ω n); omega, m⟩).2 - (sitePos ω ⟨n, false, k, hk, m⟩).2) else 0) =
          if k = H - 2 then wBnd * cPlus.2 else 0 := by
        split_ifs with h4
        · subst h4; rw [(force_term_eq (sitePos_UD_cPlus ω n m)).2]
        · rfl
      have hu5 : (if k = H - 1 then wBnd * ((sitePos ω ⟨n, true, 1, by have := blockH_ge_six (ω n); omega, m - 1⟩).2 - (sitePos ω ⟨n, false, k, hk, m⟩).2) else 0) =
          if k = H - 1 then wBnd * cMinus.2 else 0 := by
        split_ifs with h5
        · subst h5; rw [(force_term_eq (sitePos_UD_cMinus ω n m)).2]
        · rfl
      have hd1 : (if h1 : 1 ≤ k then wInt b (k - 1) 1 * ((sitePos ω ⟨n, false, k - 1, by omega, m⟩).2 - (sitePos ω ⟨n, false, k, hk, m⟩).2) else 0) =
          if 1 ≤ k then wInt b (k - 1) 1 * (-b1U.2) else 0 := by
        split_ifs with h1
        · have hstep := sitePos_U_b1 ω n (k - 1) (by omega) m
          have heq_site : (⟨n, false, (k - 1) + 1, by omega, m⟩ : Site ω) = ⟨n, false, k, hk, m⟩ := by congr 1; omega
          rw [heq_site] at hstep; rw [(force_term_neg hstep).2]
        · rfl
      have hd2 : (if h2 : 2 ≤ k then wInt b (k - 2) 2 * ((sitePos ω ⟨n, false, k - 2, by omega, m - 1⟩).2 - (sitePos ω ⟨n, false, k, hk, m⟩).2) else 0) =
          if 2 ≤ k then wInt b (k - 2) 2 * (-b2U.2) else 0 := by
        split_ifs with h2
        · have hstep := sitePos_U_b2 ω n (k - 2) (by omega) (m - 1)
          have heq_site : (⟨n, false, (k - 2) + 2, by omega, (m - 1) + 1⟩ : Site ω) = ⟨n, false, k, hk, m⟩ := by congr 1 <;> omega
          rw [heq_site] at hstep; rw [(force_term_neg hstep).2]
        · rfl
      have hd3 : (if h3 : 3 ≤ k then wInt b (k - 3) 3 * ((sitePos ω ⟨n, false, k - 3, by omega, m - 1⟩).2 - (sitePos ω ⟨n, false, k, hk, m⟩).2) else 0) =
          if 3 ≤ k then wInt b (k - 3) 3 * (-b3U.2) else 0 := by
        split_ifs with h3
        · have hstep := sitePos_U_b3 ω n (k - 3) (by omega) (m - 1)
          have heq_site : (⟨n, false, (k - 3) + 3, by omega, (m - 1) + 1⟩ : Site ω) = ⟨n, false, k, hk, m⟩ := by congr 1 <;> omega
          rw [heq_site] at hstep; rw [(force_term_neg hstep).2]
        · rfl
      have hd4 : (if k = 0 then wBnd * ((sitePos ω ⟨n - 1, true, blockH (ω (n - 1)) - 2, by have := blockH_ge_six (ω (n - 1)); omega, m⟩).2 - (sitePos ω ⟨n, false, k, hk, m⟩).2) else 0) =
          if k = 0 then wBnd * (-cMinus.2) else 0 := by
        split_ifs with h4
        · subst h4
          have hstep := sitePos_DU_cMinus ω (n - 1) m
          have heq_site : (⟨(n - 1) + 1, false, 0, by have := blockH_ge_six (ω ((n - 1) + 1)); omega, m⟩ : Site ω) = ⟨n, false, 0, hk, m⟩ := by congr 1 <;> omega
          rw [heq_site] at hstep; rw [(force_term_neg hstep).2]
        · rfl
      have hd5 : (if k = 1 then wBnd * ((sitePos ω ⟨n - 1, true, blockH (ω (n - 1)) - 1, by have := blockH_ge_six (ω (n - 1)); omega, m - 1⟩).2 - (sitePos ω ⟨n, false, k, hk, m⟩).2) else 0) =
          if k = 1 then wBnd * (-cPlus.2) else 0 := by
        split_ifs with h5
        · subst h5
          have hstep := sitePos_DU_cPlus ω (n - 1) (m - 1)
          have heq_site : (⟨(n - 1) + 1, false, 1, by have := blockH_ge_six (ω ((n - 1) + 1)); omega, (m - 1) + 1⟩ : Site ω) = ⟨n, false, 1, hk, m⟩ := by congr 1 <;> omega
          rw [heq_site] at hstep; rw [(force_term_neg hstep).2]
        · rfl
      dsimp only [b, H] at hu1 hu2 hu3 hu4 hu5 hd1 hd2 hd3 hd4 hd5 heq ⊢
      linarith [heq.2]
  · -- D-slab site: exact horizontal reflection (x ↦ -x, y ↦ y) of U-slab equilibrium!
    simp only [↓reduceIte, List.map_append, List.sum_append]
    have hrx1 : b1D.1 = -b1U.1 := by unfold b1D b1U; ring
    have hrx2 : b2D.1 = -b2U.1 := by unfold b2D b2U; ring
    have hrx3 : b3D.1 = -b3U.1 := by unfold b3D b3U; ring
    have hrxc : cMinus.1 = -cPlus.1 := by unfold cMinus cPlus; ring
    have hry1 : b1D.2 = b1U.2 := rfl
    have hry2 : b2D.2 = b2U.2 := rfl
    have hry3 : b3D.2 = b3U.2 := rfl
    have hryc : cMinus.2 = cPlus.2 := rfl
    ext
    · dsimp only
      simp only [map_sum_dite, map_sum_ite]
      have hu1 : (if h1 : k + 1 < H then wInt b k 1 * ((sitePos ω ⟨n, true, k + 1, h1, m⟩).1 - (sitePos ω ⟨n, true, k, hk, m⟩).1) else 0) =
          if k + 1 < H then -(wInt b k 1 * b1U.1) else 0 := by
        split_ifs with h1
        · rw [(force_term_eq (sitePos_D_b1 ω n k h1 m)).1, hrx1]; ring
        · rfl
      have hu2 : (if h2 : k + 2 < H then wInt b k 2 * ((sitePos ω ⟨n, true, k + 2, h2, m - 1⟩).1 - (sitePos ω ⟨n, true, k, hk, m⟩).1) else 0) =
          if k + 2 < H then -(wInt b k 2 * b2U.1) else 0 := by
        split_ifs with h2
        · rw [(force_term_eq (sitePos_D_b2 ω n k h2 m)).1, hrx2]; ring
        · rfl
      have hu3 : (if h3 : k + 3 < H then wInt b k 3 * ((sitePos ω ⟨n, true, k + 3, h3, m - 1⟩).1 - (sitePos ω ⟨n, true, k, hk, m⟩).1) else 0) =
          if k + 3 < H then -(wInt b k 3 * b3U.1) else 0 := by
        split_ifs with h3
        · rw [(force_term_eq (sitePos_D_b3 ω n k h3 m)).1, hrx3]; ring
        · rfl
      have hu4 : (if k = H - 2 then wBnd * ((sitePos ω ⟨n + 1, false, 0, by have := blockH_ge_six (ω (n + 1)); omega, m⟩).1 - (sitePos ω ⟨n, true, k, hk, m⟩).1) else 0) =
          if k = H - 2 then -(wBnd * cPlus.1) else 0 := by
        split_ifs with h4
        · subst h4; rw [(force_term_eq (sitePos_DU_cMinus ω n m)).1, hrxc]; ring
        · rfl
      have hu5 : (if k = H - 1 then wBnd * ((sitePos ω ⟨n + 1, false, 1, by have := blockH_ge_six (ω (n + 1)); omega, m + 1⟩).1 - (sitePos ω ⟨n, true, k, hk, m⟩).1) else 0) =
          if k = H - 1 then -(wBnd * cMinus.1) else 0 := by
        split_ifs with h5
        · subst h5; rw [(force_term_eq (sitePos_DU_cPlus ω n m)).1, hrxc]; ring
        · rfl
      have hd1 : (if h1 : 1 ≤ k then wInt b (k - 1) 1 * ((sitePos ω ⟨n, true, k - 1, by omega, m⟩).1 - (sitePos ω ⟨n, true, k, hk, m⟩).1) else 0) =
          if 1 ≤ k then -(wInt b (k - 1) 1 * (-b1U.1)) else 0 := by
        split_ifs with h1
        · have hstep := sitePos_D_b1 ω n (k - 1) (by omega) m
          have heq_site : (⟨n, true, (k - 1) + 1, by omega, m⟩ : Site ω) = ⟨n, true, k, hk, m⟩ := by congr 1; omega
          rw [heq_site] at hstep; rw [(force_term_neg hstep).1, hrx1]; ring
        · rfl
      have hd2 : (if h2 : 2 ≤ k then wInt b (k - 2) 2 * ((sitePos ω ⟨n, true, k - 2, by omega, m + 1⟩).1 - (sitePos ω ⟨n, true, k, hk, m⟩).1) else 0) =
          if 2 ≤ k then -(wInt b (k - 2) 2 * (-b2U.1)) else 0 := by
        split_ifs with h2
        · have hstep := sitePos_D_b2 ω n (k - 2) (by omega) (m + 1)
          have heq_site : (⟨n, true, (k - 2) + 2, by omega, (m + 1) - 1⟩ : Site ω) = ⟨n, true, k, hk, m⟩ := by congr 1 <;> omega
          rw [heq_site] at hstep; rw [(force_term_neg hstep).1, hrx2]; ring
        · rfl
      have hd3 : (if h3 : 3 ≤ k then wInt b (k - 3) 3 * ((sitePos ω ⟨n, true, k - 3, by omega, m + 1⟩).1 - (sitePos ω ⟨n, true, k, hk, m⟩).1) else 0) =
          if 3 ≤ k then -(wInt b (k - 3) 3 * (-b3U.1)) else 0 := by
        split_ifs with h3
        · have hstep := sitePos_D_b3 ω n (k - 3) (by omega) (m + 1)
          have heq_site : (⟨n, true, (k - 3) + 3, by omega, (m + 1) - 1⟩ : Site ω) = ⟨n, true, k, hk, m⟩ := by congr 1 <;> omega
          rw [heq_site] at hstep; rw [(force_term_neg hstep).1, hrx3]; ring
        · rfl
      have hd4 : (if k = 0 then wBnd * ((sitePos ω ⟨n, false, blockH (ω n) - 2, by have := blockH_ge_six (ω n); omega, m⟩).1 - (sitePos ω ⟨n, true, k, hk, m⟩).1) else 0) =
          if k = 0 then -(wBnd * (-cMinus.1)) else 0 := by
        split_ifs with h4
        · subst h4; rw [(force_term_neg (sitePos_UD_cPlus ω n m)).1, hrxc]; ring
        · rfl
      have hd5 : (if k = 1 then wBnd * ((sitePos ω ⟨n, false, blockH (ω n) - 1, by have := blockH_ge_six (ω n); omega, m + 1⟩).1 - (sitePos ω ⟨n, true, k, hk, m⟩).1) else 0) =
          if k = 1 then -(wBnd * (-cPlus.1)) else 0 := by
        split_ifs with h5
        · subst h5
          have hstep := sitePos_UD_cMinus ω n (m + 1)
          have heq_site : (⟨n, true, 1, by have := blockH_ge_six (ω n); omega, (m + 1) - 1⟩ : Site ω) = ⟨n, true, 1, hk, m⟩ := by congr 1 <;> omega
          rw [heq_site] at hstep; rw [(force_term_neg hstep).1, hrxc]; ring
        · rfl
      -- Push negations out of `if ... then -a else 0`
      have hneg_if : ∀ (p : Prop) [Decidable p] (a : ℝ), (if p then -a else 0) = -(if p then a else 0) := by
        intro p _ a; split_ifs <;> ring
      dsimp only [b, H] at hu1 hu2 hu3 hu4 hu5 hd1 hd2 hd3 hd4 hd5 heq ⊢
      rw [hu1, hu2, hu3, hu4, hu5, hd1, hd2, hd3, hd4, hd5]
      simp only [hneg_if]
      linarith [heq.1]
    · dsimp only
      simp only [map_sum_dite, map_sum_ite]
      have hu1 : (if h1 : k + 1 < H then wInt b k 1 * ((sitePos ω ⟨n, true, k + 1, h1, m⟩).2 - (sitePos ω ⟨n, true, k, hk, m⟩).2) else 0) =
          if k + 1 < H then wInt b k 1 * b1U.2 else 0 := by
        split_ifs with h1
        · rw [(force_term_eq (sitePos_D_b1 ω n k h1 m)).2, hry1]
        · rfl
      have hu2 : (if h2 : k + 2 < H then wInt b k 2 * ((sitePos ω ⟨n, true, k + 2, h2, m - 1⟩).2 - (sitePos ω ⟨n, true, k, hk, m⟩).2) else 0) =
          if k + 2 < H then wInt b k 2 * b2U.2 else 0 := by
        split_ifs with h2
        · rw [(force_term_eq (sitePos_D_b2 ω n k h2 m)).2, hry2]
        · rfl
      have hu3 : (if h3 : k + 3 < H then wInt b k 3 * ((sitePos ω ⟨n, true, k + 3, h3, m - 1⟩).2 - (sitePos ω ⟨n, true, k, hk, m⟩).2) else 0) =
          if k + 3 < H then wInt b k 3 * b3U.2 else 0 := by
        split_ifs with h3
        · rw [(force_term_eq (sitePos_D_b3 ω n k h3 m)).2, hry3]
        · rfl
      have hu4 : (if k = H - 2 then wBnd * ((sitePos ω ⟨n + 1, false, 0, by have := blockH_ge_six (ω (n + 1)); omega, m⟩).2 - (sitePos ω ⟨n, true, k, hk, m⟩).2) else 0) =
          if k = H - 2 then wBnd * cPlus.2 else 0 := by
        split_ifs with h4
        · subst h4; rw [(force_term_eq (sitePos_DU_cMinus ω n m)).2, hryc]
        · rfl
      have hu5 : (if k = H - 1 then wBnd * ((sitePos ω ⟨n + 1, false, 1, by have := blockH_ge_six (ω (n + 1)); omega, m + 1⟩).2 - (sitePos ω ⟨n, true, k, hk, m⟩).2) else 0) =
          if k = H - 1 then wBnd * cMinus.2 else 0 := by
        split_ifs with h5
        · subst h5; rw [(force_term_eq (sitePos_DU_cPlus ω n m)).2, hryc]
        · rfl
      have hd1 : (if h1 : 1 ≤ k then wInt b (k - 1) 1 * ((sitePos ω ⟨n, true, k - 1, by omega, m⟩).2 - (sitePos ω ⟨n, true, k, hk, m⟩).2) else 0) =
          if 1 ≤ k then wInt b (k - 1) 1 * (-b1U.2) else 0 := by
        split_ifs with h1
        · have hstep := sitePos_D_b1 ω n (k - 1) (by omega) m
          have heq_site : (⟨n, true, (k - 1) + 1, by omega, m⟩ : Site ω) = ⟨n, true, k, hk, m⟩ := by congr 1; omega
          rw [heq_site] at hstep; rw [(force_term_neg hstep).2, hry1]
        · rfl
      have hd2 : (if h2 : 2 ≤ k then wInt b (k - 2) 2 * ((sitePos ω ⟨n, true, k - 2, by omega, m + 1⟩).2 - (sitePos ω ⟨n, true, k, hk, m⟩).2) else 0) =
          if 2 ≤ k then wInt b (k - 2) 2 * (-b2U.2) else 0 := by
        split_ifs with h2
        · have hstep := sitePos_D_b2 ω n (k - 2) (by omega) (m + 1)
          have heq_site : (⟨n, true, (k - 2) + 2, by omega, (m + 1) - 1⟩ : Site ω) = ⟨n, true, k, hk, m⟩ := by congr 1 <;> omega
          rw [heq_site] at hstep; rw [(force_term_neg hstep).2, hry2]
        · rfl
      have hd3 : (if h3 : 3 ≤ k then wInt b (k - 3) 3 * ((sitePos ω ⟨n, true, k - 3, by omega, m + 1⟩).2 - (sitePos ω ⟨n, true, k, hk, m⟩).2) else 0) =
          if 3 ≤ k then wInt b (k - 3) 3 * (-b3U.2) else 0 := by
        split_ifs with h3
        · have hstep := sitePos_D_b3 ω n (k - 3) (by omega) (m + 1)
          have heq_site : (⟨n, true, (k - 3) + 3, by omega, (m + 1) - 1⟩ : Site ω) = ⟨n, true, k, hk, m⟩ := by congr 1 <;> omega
          rw [heq_site] at hstep; rw [(force_term_neg hstep).2, hry3]
        · rfl
      have hd4 : (if k = 0 then wBnd * ((sitePos ω ⟨n, false, blockH (ω n) - 2, by have := blockH_ge_six (ω n); omega, m⟩).2 - (sitePos ω ⟨n, true, k, hk, m⟩).2) else 0) =
          if k = 0 then wBnd * (-cMinus.2) else 0 := by
        split_ifs with h4
        · subst h4; rw [(force_term_neg (sitePos_UD_cPlus ω n m)).2, hryc]
        · rfl
      have hd5 : (if k = 1 then wBnd * ((sitePos ω ⟨n, false, blockH (ω n) - 1, by have := blockH_ge_six (ω n); omega, m + 1⟩).2 - (sitePos ω ⟨n, true, k, hk, m⟩).2) else 0) =
          if k = 1 then wBnd * (-cPlus.2) else 0 := by
        split_ifs with h5
        · subst h5
          have hstep := sitePos_UD_cMinus ω n (m + 1)
          have heq_site : (⟨n, true, 1, by have := blockH_ge_six (ω n); omega, (m + 1) - 1⟩ : Site ω) = ⟨n, true, 1, hk, m⟩ := by congr 1 <;> omega
          rw [heq_site] at hstep; rw [(force_term_neg hstep).2, hryc]
        · rfl
      dsimp only [b, H] at hu1 hu2 hu3 hu4 hu5 hd1 hd2 hd3 hd4 hd5 heq ⊢
      linarith [heq.2]

/-- Dot-product form of equilibrium at site `i`: for ANY vector `v : Vec2`,
`∑_{(j, w) ∈ incidentContacts ω i} w * dot (pos j - pos i) v = 0`. -/
lemma equilibrium_dot (ω : ℤ → Bool) (i : Site ω) (v : Vec2) :
    ((incidentContacts ω i).map (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) v)).sum = 0 := by
  have heq := equilibrium_at_site ω i
  have h1 : ((incidentContacts ω i).map (fun p => p.2 * ((sitePos ω p.1).1 - (sitePos ω i).1))).sum = 0 :=
    congrArg Prod.fst heq
  have h2 : ((incidentContacts ω i).map (fun p => p.2 * ((sitePos ω p.1).2 - (sitePos ω i).2))).sum = 0 :=
    congrArg Prod.snd heq
  have hlin : ∀ (l : List (Site ω × ℝ)),
      (l.map (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) v)).sum =
      v.1 * (l.map (fun p => p.2 * ((sitePos ω p.1).1 - (sitePos ω i).1))).sum +
      v.2 * (l.map (fun p => p.2 * ((sitePos ω p.1).2 - (sitePos ω i).2))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      unfold dot vsub
      ring
  rw [hlin, h1, h2]
  ring

/-! ### Exact Isotropic Macroscopic Stress Tensor per Block Cell `(n, m)` -/

/-- The finite list of all `2 * blockH (ω n)` sites in block-cell `(n, m)`. -/
def blockCellSites (ω : ℤ → Bool) (n m : ℤ) : List (Site ω) :=
  (List.finRange (blockH (ω n))).map (fun k => ⟨n, false, k.val, k.isLt, m⟩) ++
  (List.finRange (blockH (ω n))).map (fun k => ⟨n, true, k.val, k.isLt, m⟩)

private lemma slab_layer_sum_false (e1 e2 e3 eb1 eb2 : ℝ) :
    ((List.finRange (blockH false)).map (fun k =>
      (if k.val + 1 < blockH false then wInt false k.val 1 * e1 else 0) +
      (if k.val + 2 < blockH false then wInt false k.val 2 * e2 else 0) +
      (if k.val + 3 < blockH false then wInt false k.val 3 * e3 else 0) +
      (if k.val = blockH false - 2 then wBnd * eb1 else 0) +
      (if k.val = blockH false - 1 then wBnd * eb2 else 0))).sum =
    (4 + 5 * s2 / 2) * e1 + (4 + s2 / 2) * e2 + (4 - s2 / 2) * e3 +
      (7 * s2 / 4) * eb1 + (7 * s2 / 4) * eb2 := by
  simp only [blockH, List.finRange, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [wInt, wBnd]
  ring

private lemma slab_layer_sum_true (e1 e2 e3 eb1 eb2 : ℝ) :
    ((List.finRange (blockH true)).map (fun k =>
      (if k.val + 1 < blockH true then wInt true k.val 1 * e1 else 0) +
      (if k.val + 2 < blockH true then wInt true k.val 2 * e2 else 0) +
      (if k.val + 3 < blockH true then wInt true k.val 3 * e3 else 0) +
      (if k.val = blockH true - 2 then wBnd * eb1 else 0) +
      (if k.val = blockH true - 1 then wBnd * eb2 else 0))).sum =
    (7 + 5 * s2 / 2) * e1 + (7 + s2 / 2) * e2 + (7 - s2 / 2) * e3 +
      (7 * s2 / 4) * eb1 + (7 * s2 / 4) * eb2 := by
  simp only [blockH, List.finRange, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [wInt, wBnd]
  ring

private lemma pair_strain_sums (A : Mat2) :
    dot b1U (A.mulVec b1U) + dot b1D (A.mulVec b1D) = (25 * A.a11 + 3 * A.a22) / 14 ∧
    dot b2U (A.mulVec b2U) + dot b2D (A.mulVec b2D) = (16 * A.a11 + 12 * A.a22) / 14 ∧
    dot b3U (A.mulVec b3U) + dot b3D (A.mulVec b3D) = (A.a11 + 27 * A.a22) / 14 ∧
    dot cPlus (A.mulVec cPlus) + dot cMinus (A.mulVec cMinus) = (2 * A.a11 + 12 * A.a22) / 7 := by
  have hs7 := s7_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dot Mat2.mulVec b1U b1D; field_simp [hs7]; ring_nf; rw [s3_sq, s7_sq]; ring
  · unfold dot Mat2.mulVec b2U b2D; field_simp [hs7]; ring_nf; rw [s3_sq, s7_sq]; ring
  · unfold dot Mat2.mulVec b3U b3D; field_simp [hs7]; ring_nf; rw [s3_sq, s7_sq]; ring
  · unfold dot Mat2.mulVec cPlus cMinus; field_simp [hs7]; ring_nf; rw [s6_sq, s7_sq]; ring

/-- Macroscopic stress contraction `∑_{i ∈ cell(n,m)} ∑_{(j,w) ∈ upContacts ω i} w ⟨e, A e⟩`
equals **exactly** `√3 · (L · blockHeight (ω n)) · tr(A)` for every block type (`H = 6` or `H = 9`)
and every `2 × 2` matrix `A`. -/
theorem block_stress_isotropic (ω : ℤ → Bool) (n m : ℤ) (A : Mat2) :
    ((blockCellSites ω n m).map (fun i =>
      ((upContacts ω i).map (fun p =>
        let e := vsub (sitePos ω p.1) (sitePos ω i)
        p.2 * dot e (A.mulVec e))).sum)).sum =
    s3 * (L * blockHeight (ω n)) * A.trace := by
  have hU : ∀ (k : Fin (blockH (ω n))),
      ((upContacts ω ⟨n, false, k.val, k.isLt, m⟩).map (fun p =>
        let e := vsub (sitePos ω p.1) (sitePos ω ⟨n, false, k.val, k.isLt, m⟩)
        p.2 * dot e (A.mulVec e))).sum =
      (if k.val + 1 < blockH (ω n) then wInt (ω n) k.val 1 * dot b1U (A.mulVec b1U) else 0) +
      (if k.val + 2 < blockH (ω n) then wInt (ω n) k.val 2 * dot b2U (A.mulVec b2U) else 0) +
      (if k.val + 3 < blockH (ω n) then wInt (ω n) k.val 3 * dot b3U (A.mulVec b3U) else 0) +
      (if k.val = blockH (ω n) - 2 then wBnd * dot cPlus (A.mulVec cPlus) else 0) +
      (if k.val = blockH (ω n) - 1 then wBnd * dot cMinus (A.mulVec cMinus) else 0) := by
    intro k
    unfold upContacts
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.sum_append]
    have h1 : ((if h : k.val + 1 < blockH (ω n) then [(⟨n, false, k.val + 1, h, m⟩, wInt (ω n) k.val 1)] else []).map
        (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω ⟨n, false, k.val, k.isLt, m⟩))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω ⟨n, false, k.val, k.isLt, m⟩))))).sum =
        if k.val + 1 < blockH (ω n) then wInt (ω n) k.val 1 * dot b1U (A.mulVec b1U) else 0 := by
      rw [map_sum_dite]; split_ifs with h
      · rw [sitePos_U_b1 ω n k.val h m]
      · rfl
    have h2 : ((if h : k.val + 2 < blockH (ω n) then [(⟨n, false, k.val + 2, h, m + 1⟩, wInt (ω n) k.val 2)] else []).map
        (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω ⟨n, false, k.val, k.isLt, m⟩))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω ⟨n, false, k.val, k.isLt, m⟩))))).sum =
        if k.val + 2 < blockH (ω n) then wInt (ω n) k.val 2 * dot b2U (A.mulVec b2U) else 0 := by
      rw [map_sum_dite]; split_ifs with h
      · rw [sitePos_U_b2 ω n k.val h m]
      · rfl
    have h3 : ((if h : k.val + 3 < blockH (ω n) then [(⟨n, false, k.val + 3, h, m + 1⟩, wInt (ω n) k.val 3)] else []).map
        (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω ⟨n, false, k.val, k.isLt, m⟩))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω ⟨n, false, k.val, k.isLt, m⟩))))).sum =
        if k.val + 3 < blockH (ω n) then wInt (ω n) k.val 3 * dot b3U (A.mulVec b3U) else 0 := by
      rw [map_sum_dite]; split_ifs with h
      · rw [sitePos_U_b3 ω n k.val h m]
      · rfl
    have h4 : ((if k.val = blockH (ω n) - 2 then [(⟨n, true, 0, by have := blockH_ge_six (ω n); omega, m⟩, wBnd)] else []).map
        (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω ⟨n, false, k.val, k.isLt, m⟩))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω ⟨n, false, k.val, k.isLt, m⟩))))).sum =
        if k.val = blockH (ω n) - 2 then wBnd * dot cPlus (A.mulVec cPlus) else 0 := by
      rw [map_sum_ite]; split_ifs with h
      · have heq : (⟨n, false, k.val, k.isLt, m⟩ : Site ω) = ⟨n, false, blockH (ω n) - 2, by have := blockH_ge_six (ω n); omega, m⟩ := by
          congr 1
        rw [heq, sitePos_UD_cPlus ω n m]
      · rfl
    have h5 : ((if k.val = blockH (ω n) - 1 then [(⟨n, true, 1, by have := blockH_ge_six (ω n); omega, m - 1⟩, wBnd)] else []).map
        (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω ⟨n, false, k.val, k.isLt, m⟩))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω ⟨n, false, k.val, k.isLt, m⟩))))).sum =
        if k.val = blockH (ω n) - 1 then wBnd * dot cMinus (A.mulVec cMinus) else 0 := by
      rw [map_sum_ite]; split_ifs with h
      · have heq : (⟨n, false, k.val, k.isLt, m⟩ : Site ω) = ⟨n, false, blockH (ω n) - 1, by have := blockH_ge_six (ω n); omega, m⟩ := by
          congr 1
        rw [heq, sitePos_UD_cMinus ω n m]
      · rfl
    linarith
  have hD : ∀ (k : Fin (blockH (ω n))),
      ((upContacts ω ⟨n, true, k.val, k.isLt, m⟩).map (fun p =>
        let e := vsub (sitePos ω p.1) (sitePos ω ⟨n, true, k.val, k.isLt, m⟩)
        p.2 * dot e (A.mulVec e))).sum =
      (if k.val + 1 < blockH (ω n) then wInt (ω n) k.val 1 * dot b1D (A.mulVec b1D) else 0) +
      (if k.val + 2 < blockH (ω n) then wInt (ω n) k.val 2 * dot b2D (A.mulVec b2D) else 0) +
      (if k.val + 3 < blockH (ω n) then wInt (ω n) k.val 3 * dot b3D (A.mulVec b3D) else 0) +
      (if k.val = blockH (ω n) - 2 then wBnd * dot cMinus (A.mulVec cMinus) else 0) +
      (if k.val = blockH (ω n) - 1 then wBnd * dot cPlus (A.mulVec cPlus) else 0) := by
    intro k
    unfold upContacts
    simp only [↓reduceIte, List.map_append, List.sum_append]
    have h1 : ((if h : k.val + 1 < blockH (ω n) then [(⟨n, true, k.val + 1, h, m⟩, wInt (ω n) k.val 1)] else []).map
        (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω ⟨n, true, k.val, k.isLt, m⟩))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω ⟨n, true, k.val, k.isLt, m⟩))))).sum =
        if k.val + 1 < blockH (ω n) then wInt (ω n) k.val 1 * dot b1D (A.mulVec b1D) else 0 := by
      rw [map_sum_dite]; split_ifs with h
      · rw [sitePos_D_b1 ω n k.val h m]
      · rfl
    have h2 : ((if h : k.val + 2 < blockH (ω n) then [(⟨n, true, k.val + 2, h, m - 1⟩, wInt (ω n) k.val 2)] else []).map
        (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω ⟨n, true, k.val, k.isLt, m⟩))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω ⟨n, true, k.val, k.isLt, m⟩))))).sum =
        if k.val + 2 < blockH (ω n) then wInt (ω n) k.val 2 * dot b2D (A.mulVec b2D) else 0 := by
      rw [map_sum_dite]; split_ifs with h
      · rw [sitePos_D_b2 ω n k.val h m]
      · rfl
    have h3 : ((if h : k.val + 3 < blockH (ω n) then [(⟨n, true, k.val + 3, h, m - 1⟩, wInt (ω n) k.val 3)] else []).map
        (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω ⟨n, true, k.val, k.isLt, m⟩))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω ⟨n, true, k.val, k.isLt, m⟩))))).sum =
        if k.val + 3 < blockH (ω n) then wInt (ω n) k.val 3 * dot b3D (A.mulVec b3D) else 0 := by
      rw [map_sum_dite]; split_ifs with h
      · rw [sitePos_D_b3 ω n k.val h m]
      · rfl
    have h4 : ((if k.val = blockH (ω n) - 2 then [(⟨n + 1, false, 0, by have := blockH_ge_six (ω (n + 1)); omega, m⟩, wBnd)] else []).map
        (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω ⟨n, true, k.val, k.isLt, m⟩))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω ⟨n, true, k.val, k.isLt, m⟩))))).sum =
        if k.val = blockH (ω n) - 2 then wBnd * dot cMinus (A.mulVec cMinus) else 0 := by
      rw [map_sum_ite]; split_ifs with h
      · have heq : (⟨n, true, k.val, k.isLt, m⟩ : Site ω) = ⟨n, true, blockH (ω n) - 2, by have := blockH_ge_six (ω n); omega, m⟩ := by
          congr 1
        rw [heq, sitePos_DU_cMinus ω n m]
      · rfl
    have h5 : ((if k.val = blockH (ω n) - 1 then [(⟨n + 1, false, 1, by have := blockH_ge_six (ω (n + 1)); omega, m + 1⟩, wBnd)] else []).map
        (fun p => p.2 * dot (vsub (sitePos ω p.1) (sitePos ω ⟨n, true, k.val, k.isLt, m⟩))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω ⟨n, true, k.val, k.isLt, m⟩))))).sum =
        if k.val = blockH (ω n) - 1 then wBnd * dot cPlus (A.mulVec cPlus) else 0 := by
      rw [map_sum_ite]; split_ifs with h
      · have heq : (⟨n, true, k.val, k.isLt, m⟩ : Site ω) = ⟨n, true, blockH (ω n) - 1, by have := blockH_ge_six (ω n); omega, m⟩ := by
          congr 1
        rw [heq, sitePos_DU_cPlus ω n m]
      · rfl
    linarith
  unfold blockCellSites
  simp only [List.map_append, List.sum_append, List.map_map]
  have hU_eq : ((List.finRange (blockH (ω n))).map (fun k =>
      ((upContacts ω ⟨n, false, k.val, k.isLt, m⟩).map (fun p =>
        p.2 * dot (vsub (sitePos ω p.1) (sitePos ω ⟨n, false, k.val, k.isLt, m⟩))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω ⟨n, false, k.val, k.isLt, m⟩))))).sum)).sum =
      ((List.finRange (blockH (ω n))).map (fun k =>
        (if k.val + 1 < blockH (ω n) then wInt (ω n) k.val 1 * dot b1U (A.mulVec b1U) else 0) +
        (if k.val + 2 < blockH (ω n) then wInt (ω n) k.val 2 * dot b2U (A.mulVec b2U) else 0) +
        (if k.val + 3 < blockH (ω n) then wInt (ω n) k.val 3 * dot b3U (A.mulVec b3U) else 0) +
        (if k.val = blockH (ω n) - 2 then wBnd * dot cPlus (A.mulVec cPlus) else 0) +
        (if k.val = blockH (ω n) - 1 then wBnd * dot cMinus (A.mulVec cMinus) else 0))).sum := by
    congr 1; apply List.map_congr_left; intro k _; exact hU k
  have hD_eq : ((List.finRange (blockH (ω n))).map (fun k =>
      ((upContacts ω ⟨n, true, k.val, k.isLt, m⟩).map (fun p =>
        p.2 * dot (vsub (sitePos ω p.1) (sitePos ω ⟨n, true, k.val, k.isLt, m⟩))
          (A.mulVec (vsub (sitePos ω p.1) (sitePos ω ⟨n, true, k.val, k.isLt, m⟩))))).sum)).sum =
      ((List.finRange (blockH (ω n))).map (fun k =>
        (if k.val + 1 < blockH (ω n) then wInt (ω n) k.val 1 * dot b1D (A.mulVec b1D) else 0) +
        (if k.val + 2 < blockH (ω n) then wInt (ω n) k.val 2 * dot b2D (A.mulVec b2D) else 0) +
        (if k.val + 3 < blockH (ω n) then wInt (ω n) k.val 3 * dot b3D (A.mulVec b3D) else 0) +
        (if k.val = blockH (ω n) - 2 then wBnd * dot cMinus (A.mulVec cMinus) else 0) +
        (if k.val = blockH (ω n) - 1 then wBnd * dot cPlus (A.mulVec cPlus) else 0))).sum := by
    congr 1; apply List.map_congr_left; intro k _; exact hD k
  change ((List.finRange (blockH (ω n))).map (fun k =>
      ((upContacts ω ⟨n, false, k.val, k.isLt, m⟩).map _).sum)).sum +
    ((List.finRange (blockH (ω n))).map (fun k =>
      ((upContacts ω ⟨n, true, k.val, k.isLt, m⟩).map _).sum)).sum =
    s3 * (L * blockHeight (ω n)) * A.trace
  rw [hU_eq, hD_eq]
  obtain ⟨hsum1, hsum2, hsum3, hsumC⟩ := pair_strain_sums A
  have hs7 := s7_ne_zero
  cases hb : ω n
  · have hArea : L * blockHeight false = s3 * (4 + 2 * s2) := by
      change L * hA = s3 * (4 + 2 * s2)
      rw [hA_eq]; unfold L; field_simp [hs7]
    rw [slab_layer_sum_false, slab_layer_sum_false, hArea]
    have hcomb :
        ((4 + 5 * s2 / 2) * dot b1U (A.mulVec b1U) + (4 + s2 / 2) * dot b2U (A.mulVec b2U) +
          (4 - s2 / 2) * dot b3U (A.mulVec b3U) + (7 * s2 / 4) * dot cPlus (A.mulVec cPlus) +
          (7 * s2 / 4) * dot cMinus (A.mulVec cMinus)) +
        ((4 + 5 * s2 / 2) * dot b1D (A.mulVec b1D) + (4 + s2 / 2) * dot b2D (A.mulVec b2D) +
          (4 - s2 / 2) * dot b3D (A.mulVec b3D) + (7 * s2 / 4) * dot cMinus (A.mulVec cMinus) +
          (7 * s2 / 4) * dot cPlus (A.mulVec cPlus)) =
        (4 + 5 * s2 / 2) * (dot b1U (A.mulVec b1U) + dot b1D (A.mulVec b1D)) +
        (4 + s2 / 2) * (dot b2U (A.mulVec b2U) + dot b2D (A.mulVec b2D)) +
        (4 - s2 / 2) * (dot b3U (A.mulVec b3U) + dot b3D (A.mulVec b3D)) +
        (7 * s2 / 2) * (dot cPlus (A.mulVec cPlus) + dot cMinus (A.mulVec cMinus)) := by ring
    rw [hcomb, hsum1, hsum2, hsum3, hsumC]
    have hs : s3 * (s3 * (4 + 2 * s2)) = 3 * (4 + 2 * s2) := by
      calc s3 * (s3 * (4 + 2 * s2)) = s3 ^ 2 * (4 + 2 * s2) := by ring
        _ = 3 * (4 + 2 * s2) := by rw [s3_sq]
    rw [hs]; unfold Mat2.trace; ring
  · have hArea : L * blockHeight true = s3 * (7 + 2 * s2) := by
      change L * hB = s3 * (7 + 2 * s2)
      rw [hB_eq]; unfold L; field_simp [hs7]
    rw [slab_layer_sum_true, slab_layer_sum_true, hArea]
    have hcomb :
        ((7 + 5 * s2 / 2) * dot b1U (A.mulVec b1U) + (7 + s2 / 2) * dot b2U (A.mulVec b2U) +
          (7 - s2 / 2) * dot b3U (A.mulVec b3U) + (7 * s2 / 4) * dot cPlus (A.mulVec cPlus) +
          (7 * s2 / 4) * dot cMinus (A.mulVec cMinus)) +
        ((7 + 5 * s2 / 2) * dot b1D (A.mulVec b1D) + (7 + s2 / 2) * dot b2D (A.mulVec b2D) +
          (7 - s2 / 2) * dot b3D (A.mulVec b3D) + (7 * s2 / 4) * dot cMinus (A.mulVec cMinus) +
          (7 * s2 / 4) * dot cPlus (A.mulVec cPlus)) =
        (7 + 5 * s2 / 2) * (dot b1U (A.mulVec b1U) + dot b1D (A.mulVec b1D)) +
        (7 + s2 / 2) * (dot b2U (A.mulVec b2U) + dot b2D (A.mulVec b2D)) +
        (7 - s2 / 2) * (dot b3U (A.mulVec b3U) + dot b3D (A.mulVec b3D)) +
        (7 * s2 / 2) * (dot cPlus (A.mulVec cPlus) + dot cMinus (A.mulVec cMinus)) := by ring
    rw [hcomb, hsum1, hsum2, hsum3, hsumC]
    have hs : s3 * (s3 * (7 + 2 * s2)) = 3 * (7 + 2 * s2) := by
      calc s3 * (s3 * (7 + 2 * s2)) = s3 ^ 2 * (7 + 2 * s2) := by ring
        _ = 3 * (7 + 2 * s2) := by rw [s3_sq]
    rw [hs]; unfold Mat2.trace; ring

end TorquatoStillinger
