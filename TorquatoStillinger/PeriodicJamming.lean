module

public import TorquatoStillinger.Jamming

@[expose] public section


/-!
# Finite-Periodic (Torus) DTSC Strict Jamming and Decaying-Displacement Jamming

This module complements `TorquatoStillinger/Jamming.lean` by establishing two additional
non-vacuous strict-jamming theorems for the planar `Σ7` twin-slab family `Sigma7Packing ω`:

1. **`sigma7_periodicStrictlyJammed` (Finite-periodic torus DTSC strict jamming)**:
   For every `q`-periodic slab sequence `ω : ℤ → Bool` (`q ≥ 1`) with vertical period
   `H_q = blockBaseY ω q = ∑_{0 ≤ n < q} blockHeight (ω n)` and every horizontal repeat
   `M₀ ≥ 1`, the finite quotient packing on the 2-torus `ℝ² / (M₀ L ℤ × H_q ℤ)` is strictly
   jammed in the exact finite-periodic sense of Donev–Torquato–Stillinger–Connelly (2004):
   every first-order flex `v(p) = A p + u(p)` with `tr(A) ≤ 0` and `(M₀ L, H_q)`-periodic `u`
   has `A + Aᵀ = 0` and `u` constant on `Sigma7Packing ω`.
   (In particular, if `A` is symmetric then `A = 0` and `u` is a uniform rigid translation.)

2. **`sigma7_decayingStrictlyJammed` (Horizontally periodic, vertically decaying strict jamming)**:
   For **every** bi-infinite sequence `ω : ℤ → Bool` (including the linearly repetitive non-Pisot
   counterexample `omegaSub`) and every horizontal repeat `M₀ ≥ 1`, every first-order flex
   `v(p) = A p + u(p)` with `tr(A) ≤ 0`, horizontally `M₀ L`-periodic `u`, and `u(p) → 0` as
   `|p.2| → ∞` satisfies `A + Aᵀ = 0` and `u ≡ 0` on `Sigma7Packing ω`.
   This is the exact 2D analogue of the in-plane CSL-periodic, vertically decaying global jamming
   convention used in dimension 3.
-/

namespace TorquatoStillinger

/-! ### Definitions -/

/-- **Finite-periodic (torus) strict jamming** (Donev–Torquato–Stillinger–Connelly):
for a packing `X ⊆ ℝ²` periodic under the rectangular lattice `T₁ ℤ × T₂ ℤ`, every
contact-preserving first-order motion `v(p) = A p + u(p)` with `tr(A) ≤ 0` and
`(T₁, T₂)`-periodic microscopic field `u` must be a rigid-body motion (`A + Aᵀ = 0` and
`u` constant on `X`). -/
def IsPeriodicStrictlyJammed (X : Set Vec2) (T₁ T₂ : ℝ) : Prop :=
  ∀ (A : Mat2) (u : Vec2 → Vec2),
    A.trace ≤ 0 →
    (∀ p ∈ X, u (p.1 + T₁, p.2) = u p) →
    (∀ p ∈ X, u (p.1, p.2 + T₂) = u p) →
    IsInfinitesimalFlex X (fun p => vadd (A.mulVec p) (u p)) →
    A.isSkewSymm ∧ ∀ p ∈ X, ∀ q ∈ X, u p = u q

/-- **Horizontally periodic, vertically decaying strict jamming**:
every contact-preserving first-order motion `v(p) = A p + u(p)` with `tr(A) ≤ 0`, horizontally
`T₁`-periodic `u`, and `u(p) → 0` as `|p.2| → ∞` must satisfy `A + Aᵀ = 0` and `u ≡ 0` on `X`. -/
def IsDecayingStrictlyJammed (X : Set Vec2) (T₁ : ℝ) : Prop :=
  ∀ (A : Mat2) (u : Vec2 → Vec2),
    A.trace ≤ 0 →
    (∀ p ∈ X, u (p.1 + T₁, p.2) = u p) →
    (∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ p ∈ X, Y ≤ |p.2| → normSq (u p) ≤ ε) →
    IsInfinitesimalFlex X (fun p => vadd (A.mulVec p) (u p)) →
    A.isSkewSymm ∧ ∀ p ∈ X, u p = (0, 0)

/-! ### Helper lemmas for site shifts, periodicity, and list sums -/

private lemma sitePos_y_bounds (ω : ℤ → Bool) (i : Site ω) :
    blockBaseY ω i.blk ≤ (sitePos ω i).2 ∧ (sitePos ω i).2 < blockBaseY ω (i.blk + 1) := by
  rcases i with ⟨n, isD, k, hk, m⟩
  unfold sitePos
  rw [blockBaseY_succ]
  unfold blockHeight slabSpan
  have hk_le : (k : ℝ) ≤ ((blockH (ω n) - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k ≤ blockH (ω n) - 1)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hdy := dy1_pos
  have hsy := sy_pos
  cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · constructor <;> nlinarith
  · constructor <;> nlinarith

private lemma list_sum_nonneg_of {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma single_le_list_sum {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ x ∈ l, 0 ≤ f x) {a : α} (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hat
    · linarith [list_sum_nonneg_of t f (fun x hx => h x (List.mem_cons_of_mem a hx))]
    · linarith [h b (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem b hx)) hat]

private lemma list_sum_le_card_mul {α : Type*} (l : List α) (f : α → ℝ) (B : ℝ)
    (h : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma list_sum_eq_zero_of {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, h a (List.mem_cons_self ..), zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma abs_dot_le_of_unit {e u : Vec2} (he : normSq e = 1) {r : ℝ} (hr : 0 ≤ r)
    (hu : normSq u ≤ r ^ 2) : |dot e u| ≤ r := by
  have hcs : (dot e u) ^ 2 ≤ normSq e * normSq u := by
    unfold normSq dot
    nlinarith [sq_nonneg (e.1 * u.2 - e.2 * u.1)]
  rw [he, one_mul] at hcs
  have hsq : (dot e u) ^ 2 ≤ r ^ 2 := le_trans hcs hu
  rw [abs_le]
  constructor <;> nlinarith

/-- Horizontal shift of a site by `d` periods `L`. -/
def shiftHorz {ω : ℤ → Bool} (i : Site ω) (d : ℤ) : Site ω :=
  ⟨i.blk, i.isD, i.layer, i.hlayer, i.horz + d⟩

private lemma shiftHorz_upContacts {ω : ℤ → Bool} {i j : Site ω} {w : ℝ} (d : ℤ)
    (h : (j, w) ∈ upContacts ω i) :
    (shiftHorz j d, w) ∈ upContacts ω (shiftHorz i d) := by
  rcases i with ⟨n, isD, k, hk, m⟩
  unfold upContacts at h ⊢
  dsimp only [shiftHorz] at h ⊢
  cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at h ⊢
  · rcases h with ((((h1 | h2) | h3) | h4) | h5)
    · left; left; left; left; split_ifs at h1 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1 ⊢
        rcases h1 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · cases h1
    · left; left; left; right; split_ifs at h2 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2 ⊢
        rcases h2 with ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩; dsimp only [shiftHorz]; congr 1; ring
      · cases h2
    · left; left; right; split_ifs at h3 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h3 ⊢
        rcases h3 with ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩; dsimp only [shiftHorz]; congr 1; ring
      · cases h3
    · left; right; split_ifs at h4 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h4 ⊢
        rcases h4 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · cases h4
    · right; split_ifs at h5 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h5 ⊢
        rcases h5 with ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩; dsimp only [shiftHorz]; congr 1; ring
      · cases h5
  · rcases h with ((((h1 | h2) | h3) | h4) | h5)
    · left; left; left; left; split_ifs at h1 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1 ⊢
        rcases h1 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · cases h1
    · left; left; left; right; split_ifs at h2 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2 ⊢
        rcases h2 with ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩; dsimp only [shiftHorz]; congr 1; ring
      · cases h2
    · left; left; right; split_ifs at h3 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h3 ⊢
        rcases h3 with ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩; dsimp only [shiftHorz]; congr 1; ring
      · cases h3
    · left; right; split_ifs at h4 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h4 ⊢
        rcases h4 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · cases h4
    · right; split_ifs at h5 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h5 ⊢
        rcases h5 with ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩; dsimp only [shiftHorz]; congr 1; ring
      · cases h5

private lemma periodic_omega_mul {ω : ℤ → Bool} {q : ℕ} (hper : ∀ n : ℤ, ω (n + q) = ω n) :
    ∀ (t : ℤ) (n : ℤ), ω (n + t * (q : ℤ)) = ω n := by
  have hnat : ∀ (k : ℕ) (n : ℤ), ω (n + (k : ℤ) * (q : ℤ)) = ω n := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      have e : n + ((k + 1 : ℕ) : ℤ) * (q : ℤ) = (n + (k : ℤ) * (q : ℤ)) + (q : ℤ) := by
        push_cast; ring
      rw [e, hper, ih]
  intro t n
  cases t with
  | ofNat k => exact hnat k n
  | negSucc k =>
    have hsub := hnat (k + 1) (n + Int.negSucc k * (q : ℤ))
    have e : n + Int.negSucc k * (q : ℤ) + ((k + 1 : ℕ) : ℤ) * (q : ℤ) = n := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [e] at hsub
    exact hsub.symm

private lemma blockBaseY_periodic_shift {ω : ℤ → Bool} {q : ℕ}
    (hper : ∀ n : ℤ, ω (n + q) = ω n) :
    ∀ (t : ℤ) (n : ℤ), blockBaseY ω (n + t * (q : ℤ)) =
      blockBaseY ω n + (t : ℝ) * blockBaseY ω (q : ℤ) := by
  have hstep : ∀ n : ℤ, blockBaseY ω (n + (q : ℤ)) = blockBaseY ω n + blockBaseY ω (q : ℤ) := by
    have hdiff : ∀ n : ℤ, blockBaseY ω (n + (q : ℤ)) - blockBaseY ω n = blockBaseY ω (q : ℤ) := by
      have h0 : blockBaseY ω (0 + (q : ℤ)) - blockBaseY ω 0 = blockBaseY ω (q : ℤ) := by
        simp [blockBaseY]
      have hsucc : ∀ m : ℤ,
          blockBaseY ω (m + 1 + (q : ℤ)) - blockBaseY ω (m + 1) =
          blockBaseY ω (m + (q : ℤ)) - blockBaseY ω m := by
        intro m
        rw [show m + 1 + (q : ℤ) = (m + (q : ℤ)) + 1 by ring, blockBaseY_succ, blockBaseY_succ,
            hper m]
        ring
      intro n
      have hnat : ∀ k : ℕ, blockBaseY ω ((k : ℤ) + (q : ℤ)) - blockBaseY ω (k : ℤ) = blockBaseY ω (q : ℤ) := by
        intro k
        induction k with
        | zero => simp [blockBaseY]
        | succ k ih =>
          rw [Nat.cast_succ, hsucc (k : ℤ), ih]
      cases n with
      | ofNat k => exact hnat k
      | negSucc k =>
        have hneg : ∀ k : ℕ, blockBaseY ω (-(k : ℤ) + (q : ℤ)) - blockBaseY ω (-(k : ℤ)) = blockBaseY ω (q : ℤ) := by
          intro k
          induction k with
          | zero => simp [blockBaseY]
          | succ k ih =>
            have hs := hsucc (-(k + 1 : ℕ))
            rw [show (-(k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at hs
            linarith
        have := hneg (k + 1)
        rwa [Int.negSucc_eq]
    intro n; linarith [hdiff n]
  have hnat : ∀ (k : ℕ) (n : ℤ), blockBaseY ω (n + (k : ℤ) * (q : ℤ)) =
      blockBaseY ω n + (k : ℝ) * blockBaseY ω (q : ℤ) := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      rw [show n + ((k + 1 : ℕ) : ℤ) * (q : ℤ) = (n + (k : ℤ) * (q : ℤ)) + (q : ℤ) by push_cast; ring,
          hstep, ih]
      push_cast; ring
  intro t n
  cases t with
  | ofNat k => exact hnat k n
  | negSucc k =>
    have h1 := hnat (k + 1) (n + Int.negSucc k * (q : ℤ))
    have e : n + Int.negSucc k * (q : ℤ) + ((k + 1 : ℕ) : ℤ) * (q : ℤ) = n := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [e] at h1
    have hcast : (Int.negSucc k : ℝ) = -((k + 1 : ℕ) : ℝ) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [hcast]; linarith

/-- Combined vertical (by `t * q` blocks) and horizontal (by `d` periods) shift of a site
for a `q`-periodic slab sequence `ω`. -/
def shiftPer {ω : ℤ → Bool} {q : ℕ} (hper : ∀ n : ℤ, ω (n + q) = ω n)
    (i : Site ω) (t d : ℤ) : Site ω :=
  ⟨i.blk + t * (q : ℤ), i.isD, i.layer, by rw [periodic_omega_mul hper]; exact i.hlayer, i.horz + d⟩

private lemma sitePos_shiftPer {ω : ℤ → Bool} {q : ℕ} (hper : ∀ n : ℤ, ω (n + q) = ω n)
    (i : Site ω) (t d : ℤ) :
    sitePos ω (shiftPer hper i t d) =
      vadd (sitePos ω i) ((d : ℝ) * L, (t : ℝ) * blockBaseY ω (q : ℤ)) := by
  unfold sitePos shiftPer vadd
  simp only [periodic_omega_mul hper, blockBaseY_periodic_shift hper]
  cases i.isD <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add] <;> ext <;> dsimp <;> ring

private lemma shiftPer_upContacts {ω : ℤ → Bool} {q : ℕ} (hper : ∀ n : ℤ, ω (n + q) = ω n)
    {i j : Site ω} {w : ℝ} (t d : ℤ) (h : (j, w) ∈ upContacts ω i) :
    (shiftPer hper j t d, w) ∈ upContacts ω (shiftPer hper i t d) := by
  rcases i with ⟨n, isD, k, hk, m⟩
  have hωn : ω (n + t * (q : ℤ)) = ω n := periodic_omega_mul hper t n
  unfold upContacts at h ⊢
  dsimp only [shiftPer] at h ⊢
  cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, hωn] at h ⊢
  · rcases h with ((((h1 | h2) | h3) | h4) | h5)
    · left; left; left; left; split_ifs at h1 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1 ⊢
        rcases h1 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · cases h1
    · left; left; left; right; split_ifs at h2 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2 ⊢
        rcases h2 with ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩; dsimp only [shiftPer]; congr 1; ring
      · cases h2
    · left; left; right; split_ifs at h3 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h3 ⊢
        rcases h3 with ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩; dsimp only [shiftPer]; congr 1; ring
      · cases h3
    · left; right; split_ifs at h4 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h4 ⊢
        rcases h4 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · cases h4
    · right; split_ifs at h5 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h5 ⊢
        rcases h5 with ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩; dsimp only [shiftPer]; congr 1; ring
      · cases h5
  · rcases h with ((((h1 | h2) | h3) | h4) | h5)
    · left; left; left; left; split_ifs at h1 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1 ⊢
        rcases h1 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · cases h1
    · left; left; left; right; split_ifs at h2 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2 ⊢
        rcases h2 with ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩; dsimp only [shiftPer]; congr 1; ring
      · cases h2
    · left; left; right; split_ifs at h3 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h3 ⊢
        rcases h3 with ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩; dsimp only [shiftPer]; congr 1; ring
      · cases h3
    · left; right; split_ifs at h4 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h4 ⊢
        rcases h4 with ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩; dsimp only [shiftPer]; congr 1; ring
      · cases h4
    · right; split_ifs at h5 ⊢
      · simp only [List.mem_singleton, Prod.mk.injEq] at h5 ⊢
        rcases h5 with ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩; dsimp only [shiftPer]; congr 1 <;> ring
      · cases h5

/-- Integer-multiple horizontal periodicity of `u` on `Sigma7Packing ω`. -/
private lemma u_shiftHorz {ω : ℤ → Bool} {M₀ : ℕ} {u : Vec2 → Vec2}
    (huX : ∀ p ∈ Sigma7Packing ω, u (p.1 + (M₀ : ℝ) * L, p.2) = u p) :
    ∀ (t : ℤ) (i : Site ω), u (sitePos ω (shiftHorz i (t * (M₀ : ℤ)))) = u (sitePos ω i) := by
  have hstep : ∀ i : Site ω, u (sitePos ω (shiftHorz i (M₀ : ℤ))) = u (sitePos ω i) := by
    intro i
    have hpos : sitePos ω (shiftHorz i (M₀ : ℤ)) = ((sitePos ω i).1 + (M₀ : ℝ) * L, (sitePos ω i).2) := by
      unfold shiftHorz; rw [sitePos_horz_add]; unfold vadd; ext <;> simp
    rw [hpos]
    exact huX (sitePos ω i) ⟨i, rfl⟩
  have hnat : ∀ (k : ℕ) (i : Site ω),
      u (sitePos ω (shiftHorz i ((k : ℤ) * (M₀ : ℤ)))) = u (sitePos ω i) := by
    intro k
    induction k with
    | zero => intro i; simp [shiftHorz]
    | succ k ih =>
      intro i
      have e : shiftHorz i (((k + 1 : ℕ) : ℤ) * (M₀ : ℤ)) =
          shiftHorz (shiftHorz i ((k : ℤ) * (M₀ : ℤ))) (M₀ : ℤ) := by
        unfold shiftHorz; congr 1; push_cast; ring
      rw [e, hstep, ih]
  intro t i
  cases t with
  | ofNat k => exact hnat k i
  | negSucc k =>
    have h1 := hnat (k + 1) (shiftHorz i (Int.negSucc k * (M₀ : ℤ)))
    have e : shiftHorz (shiftHorz i (Int.negSucc k * (M₀ : ℤ))) (((k + 1 : ℕ) : ℤ) * (M₀ : ℤ)) = i := by
      rcases i with ⟨n, isD, l, hl, m⟩
      unfold shiftHorz; congr 1; rw [Int.negSucc_eq]; push_cast; ring
    rw [e] at h1
    exact h1.symm

/-- Integer-multiple `(M₀ L, H_q)` periodicity of `u` on `Sigma7Packing ω`. -/
private lemma u_shiftPer {ω : ℤ → Bool} {q M₀ : ℕ} (hper : ∀ n : ℤ, ω (n + q) = ω n)
    {u : Vec2 → Vec2}
    (huX : ∀ p ∈ Sigma7Packing ω, u (p.1 + (M₀ : ℝ) * L, p.2) = u p)
    (huY : ∀ p ∈ Sigma7Packing ω, u (p.1, p.2 + blockBaseY ω (q : ℤ)) = u p) :
    ∀ (t d : ℤ) (i : Site ω),
      u (sitePos ω (shiftPer hper i t (d * (M₀ : ℤ)))) = u (sitePos ω i) := by
  have hYstep : ∀ i : Site ω, u (sitePos ω (shiftPer hper i 1 0)) = u (sitePos ω i) := by
    intro i
    have hpos : sitePos ω (shiftPer hper i 1 0) = ((sitePos ω i).1, (sitePos ω i).2 + blockBaseY ω (q : ℤ)) := by
      rw [sitePos_shiftPer]; unfold vadd; ext <;> simp
    rw [hpos]
    exact huY (sitePos ω i) ⟨i, rfl⟩
  have hYnat : ∀ (k : ℕ) (i : Site ω), u (sitePos ω (shiftPer hper i (k : ℤ) 0)) = u (sitePos ω i) := by
    intro k
    induction k with
    | zero =>
      intro i
      have e : shiftPer hper i 0 0 = i := by
        rcases i with ⟨n, isD, l, hl, m⟩; unfold shiftPer; simp
      simp only [Nat.cast_zero]; rw [e]
    | succ k ih =>
      intro i
      have e : shiftPer hper i ((k + 1 : ℕ) : ℤ) 0 = shiftPer hper (shiftPer hper i (k : ℤ) 0) 1 0 := by
        rcases i with ⟨n, isD, l, hl, m⟩; unfold shiftPer; congr 1 <;> push_cast <;> ring
      rw [e, hYstep, ih]
  have hYint : ∀ (t : ℤ) (i : Site ω), u (sitePos ω (shiftPer hper i t 0)) = u (sitePos ω i) := by
    intro t i
    cases t with
    | ofNat k => exact hYnat k i
    | negSucc k =>
      have h1 := hYnat (k + 1) (shiftPer hper i (Int.negSucc k) 0)
      have e : shiftPer hper (shiftPer hper i (Int.negSucc k) 0) ((k + 1 : ℕ) : ℤ) 0 = i := by
        rcases i with ⟨n, isD, l, hl, m⟩
        unfold shiftPer; congr 1
        · rw [Int.negSucc_eq]; push_cast; ring
        · ring
      rw [e] at h1
      exact h1.symm
  intro t d i
  have e : shiftPer hper i t (d * (M₀ : ℤ)) = shiftHorz (shiftPer hper i t 0) (d * (M₀ : ℤ)) := by
    rcases i with ⟨n, isD, l, hl, m⟩; unfold shiftPer shiftHorz; simp
  rw [e, u_shiftHorz huX, hYint]

/-! ### Part 1: Finite-Periodic (Torus) DTSC Strict Jamming -/

set_option maxHeartbeats 800000 in
/-- **Finite-periodic (torus) DTSC strict jamming** for every periodic `Σ7` twin-slab packing.
For any `q`-periodic `ω : ℤ → Bool` (`q ≥ 1`) and any horizontal repeat `M₀ ≥ 1`, the quotient
packing on `ℝ² / (M₀ L ℤ × H_q ℤ)` (`H_q = blockBaseY ω q`) is strictly jammed in the exact
Donev–Torquato–Stillinger–Connelly sense: every volume-nonincreasing periodic flex has
skew-symmetric macroscopic strain `A` and constant microscopic translation `u`. -/
theorem sigma7_periodicStrictlyJammed (ω : ℤ → Bool) (q : ℕ) (hq : 0 < q)
    (hper : ∀ n : ℤ, ω (n + q) = ω n) (M₀ : ℕ) (hM₀ : 0 < M₀) :
    IsPeriodicStrictlyJammed (Sigma7Packing ω) ((M₀ : ℝ) * L) (blockBaseY ω (q : ℤ)) := by
  intro A u htr huX huY hflex
  set v : Vec2 → Vec2 := fun p => vadd (A.mulVec p) (u p)
  set vs : Site ω → Vec2 := fun s => v (sitePos ω s)
  -- Step 1: `u` is bounded on `Sigma7Packing ω` because it takes only values on the finite torus cell
  set D₀ : Finset (Site ω) := boxSites ω 0 (q : ℤ) 0 (M₀ : ℤ)
  set M : ℝ := ∑ s ∈ D₀, normSq (u (sitePos ω s))
  have hu_bound : ∀ p ∈ Sigma7Packing ω, normSq (u p) ≤ M := by
    rintro _ ⟨i, rfl⟩
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hMZ : (0 : ℤ) < (M₀ : ℤ) := by exact_mod_cast hM₀
    set t : ℤ := -(i.blk / (q : ℤ))
    set d : ℤ := -(i.horz / (M₀ : ℤ))
    set i' : Site ω := shiftPer hper i t (d * (M₀ : ℤ))
    have hi'_mem : i' ∈ D₀ := by
      rw [mem_boxSites]
      dsimp only [i', shiftPer, t, d]
      have h1 := Int.emod_nonneg i.blk (ne_of_gt hqZ)
      have h2 := Int.emod_lt_of_pos i.blk hqZ
      have h3 := Int.emod_nonneg i.horz (ne_of_gt hMZ)
      have h4 := Int.emod_lt_of_pos i.horz hMZ
      have hd1 := Int.ediv_mul_add_emod i.blk (q : ℤ)
      have hd2 := Int.ediv_mul_add_emod i.horz (M₀ : ℤ)
      have e1 : i.blk + -(i.blk / (q : ℤ)) * (q : ℤ) = i.blk % (q : ℤ) := by linarith
      have e2 : i.horz + -(i.horz / (M₀ : ℤ)) * (M₀ : ℤ) = i.horz % (M₀ : ℤ) := by linarith
      omega
    have hu_eq : u (sitePos ω i) = u (sitePos ω i') := (u_shiftPer hper huX huY t d i).symm
    rw [hu_eq]
    exact Finset.single_le_sum (fun s _ => normSq_nonneg (u (sitePos ω s))) hi'_mem
  -- Step 2: Every active contact has exact zero stretch via `box_weighted_stretch_bound`
  obtain ⟨C, hC0, hbox⟩ := box_weighted_stretch_bound ω A u M hu_bound hflex
  have hzero : ∀ (i₀ j₀ : Site ω) (w₀ : ℝ), (j₀, w₀) ∈ upContacts ω i₀ →
      edgeStretch ω vs i₀ j₀ = 0 := by
    intro i₀ j₀ w₀ hw₀
    have hst_nn : 0 ≤ edgeStretch ω vs i₀ j₀ := edgeStretch_nonneg_of_flex hflex hw₀
    have hw_ge : (1 : ℝ) / 2 ≤ w₀ := (mem_upContacts_isContact hw₀).2.1
    by_contra hne
    have hst_pos : 0 < edgeStretch ω vs i₀ j₀ := lt_of_le_of_ne hst_nn (Ne.symm hne)
    set δ : ℝ := w₀ * edgeStretch ω vs i₀ j₀
    have hδ : 0 < δ := mul_pos (by linarith) hst_pos
    -- Shift `(i₀, j₀)` into fundamental cell `[0, q) × [0, M₀)`
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hMZ : (0 : ℤ) < (M₀ : ℤ) := by exact_mod_cast hM₀
    set t₀ : ℤ := -(i₀.blk / (q : ℤ))
    set d₀ : ℤ := -(i₀.horz / (M₀ : ℤ))
    set i' : Site ω := shiftPer hper i₀ t₀ (d₀ * (M₀ : ℤ))
    set j' : Site ω := shiftPer hper j₀ t₀ (d₀ * (M₀ : ℤ))
    have hw' : (j', w₀) ∈ upContacts ω i' := shiftPer_upContacts hper t₀ (d₀ * (M₀ : ℤ)) hw₀
    have hi'_blk : 0 ≤ i'.blk ∧ i'.blk < (q : ℤ) := by
      dsimp only [i', shiftPer, t₀]
      have h1 := Int.emod_nonneg i₀.blk (ne_of_gt hqZ)
      have h2 := Int.emod_lt_of_pos i₀.blk hqZ
      have hd1 := Int.ediv_mul_add_emod i₀.blk (q : ℤ)
      have e1 : i₀.blk + -(i₀.blk / (q : ℤ)) * (q : ℤ) = i₀.blk % (q : ℤ) := by linarith
      omega
    have hi'_horz : 0 ≤ i'.horz ∧ i'.horz < (M₀ : ℤ) := by
      dsimp only [i', shiftPer, d₀]
      have h3 := Int.emod_nonneg i₀.horz (ne_of_gt hMZ)
      have h4 := Int.emod_lt_of_pos i₀.horz hMZ
      have hd2 := Int.ediv_mul_add_emod i₀.horz (M₀ : ℤ)
      have e2 : i₀.horz + -(i₀.horz / (M₀ : ℤ)) * (M₀ : ℤ) = i₀.horz % (M₀ : ℤ) := by linarith
      omega
    -- Any `(a, b)` shift of `(i', j')` has the exact same edgeStretch as `(i₀, j₀)`
    have hstretch_shift : ∀ (a b : ℤ),
        edgeStretch ω vs (shiftPer hper i' a (b * (M₀ : ℤ))) (shiftPer hper j' a (b * (M₀ : ℤ))) =
        edgeStretch ω vs i₀ j₀ := by
      intro a b
      have hp_i : sitePos ω (shiftPer hper i' a (b * (M₀ : ℤ))) =
          vadd (sitePos ω i') (((b * (M₀ : ℤ) : ℤ) : ℝ) * L, (a : ℝ) * blockBaseY ω (q : ℤ)) :=
        sitePos_shiftPer hper i' a (b * (M₀ : ℤ))
      have hp_j : sitePos ω (shiftPer hper j' a (b * (M₀ : ℤ))) =
          vadd (sitePos ω j') (((b * (M₀ : ℤ) : ℤ) : ℝ) * L, (a : ℝ) * blockBaseY ω (q : ℤ)) :=
        sitePos_shiftPer hper j' a (b * (M₀ : ℤ))
      have hp_i' : sitePos ω i' =
          vadd (sitePos ω i₀) (((d₀ * (M₀ : ℤ) : ℤ) : ℝ) * L, (t₀ : ℝ) * blockBaseY ω (q : ℤ)) :=
        sitePos_shiftPer hper i₀ t₀ (d₀ * (M₀ : ℤ))
      have hp_j' : sitePos ω j' =
          vadd (sitePos ω j₀) (((d₀ * (M₀ : ℤ) : ℤ) : ℝ) * L, (t₀ : ℝ) * blockBaseY ω (q : ℤ)) :=
        sitePos_shiftPer hper j₀ t₀ (d₀ * (M₀ : ℤ))
      have hui : u (sitePos ω (shiftPer hper i' a (b * (M₀ : ℤ)))) = u (sitePos ω i₀) := by
        rw [u_shiftPer hper huX huY a b i', u_shiftPer hper huX huY t₀ d₀ i₀]
      have huj : u (sitePos ω (shiftPer hper j' a (b * (M₀ : ℤ)))) = u (sitePos ω j₀) := by
        rw [u_shiftPer hper huX huY a b j', u_shiftPer hper huX huY t₀ d₀ j₀]
      unfold edgeStretch vs v
      rw [hui, huj, hp_i, hp_j, hp_i', hp_j']
      unfold dot vadd vsub Mat2.mulVec
      ring
    -- Choose large integer multiplier `n` so `(n - 2)^2 * δ > C * n * q * M₀`
    obtain ⟨n, hn⟩ := exists_nat_gt (C * (q : ℝ) * (M₀ : ℝ) / δ + 10)
    have hn3 : 3 ≤ n := by
      have : (0 : ℝ) ≤ C * (q : ℝ) * (M₀ : ℝ) / δ := by positivity
      have : (10 : ℝ) < (n : ℝ) := by linarith
      have : 10 < n := by exact_mod_cast this
      omega
    set K : ℕ := n * q * M₀
    have hK2 : 2 ≤ K := by
      have h1 : 1 ≤ q * M₀ := Nat.mul_pos hq hM₀
      have : 3 ≤ n * (q * M₀) := by nlinarith
      simpa [K, Nat.mul_assoc] using (by omega : 2 ≤ n * (q * M₀))
    have hup := hbox K hK2
    have hY_nn : 0 ≤ blockBaseY ω (K : ℤ) - blockBaseY ω 0 := by
      have := blockBaseY_mono ω (show (0 : ℤ) ≤ (K : ℤ) by omega)
      linarith
    have htr_le : s3 * (K : ℝ) * L * (blockBaseY ω (K : ℤ) - blockBaseY ω 0) * A.trace ≤ 0 := by
      have hfac : 0 ≤ s3 * (K : ℝ) * L * (blockBaseY ω (K : ℤ) - blockBaseY ω 0) := by
        have := s3_pos; have := L_pos; positivity
      nlinarith
    have hbox_le :
        ∑ i ∈ boxSites ω 0 (K : ℤ) 0 (K : ℤ), ((upContacts ω i).map (fun p =>
          if p.1 ∈ boxSites ω 0 (K : ℤ) 0 (K : ℤ) then p.2 * edgeStretch ω vs i p.1 else 0)).sum ≤
        C * (K : ℝ) := by
      linarith
    -- Lower bound: `(n - 2)^2` interior translates inside `boxSites ω 0 K 0 K`
    set Idx : Finset (ℕ × ℕ) := Finset.Ico 1 (n - 1) ×ˢ Finset.Ico 1 (n - 1)
    let f : ℕ × ℕ → Site ω := fun ab => shiftPer hper i' (ab.1 : ℤ) ((ab.2 : ℤ) * (M₀ : ℤ))
    have hf_inj : Set.InjOn f (Idx : Set (ℕ × ℕ)) := by
      intro ab₁ _ ab₂ _ heq
      have hblk := congrArg Site.blk heq
      have hhorz := congrArg Site.horz heq
      dsimp only [f, shiftPer] at hblk hhorz
      have h1 : (ab₁.1 : ℤ) = (ab₂.1 : ℤ) := by nlinarith
      have h2 : (ab₁.2 : ℤ) = (ab₂.2 : ℤ) := by nlinarith
      exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
    have hstep_j' := upContacts_step_bounds hw'
    have hf_mem : ∀ ab ∈ Idx, f ab ∈ boxSites ω 0 (K : ℤ) 0 (K : ℤ) ∧
        shiftPer hper j' (ab.1 : ℤ) ((ab.2 : ℤ) * (M₀ : ℤ)) ∈ boxSites ω 0 (K : ℤ) 0 (K : ℤ) := by
      intro ab hab
      simp only [Idx, Finset.mem_product, Finset.mem_Ico] at hab
      rcases hab with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
      have hK_eq : (K : ℤ) = (n : ℤ) * (q : ℤ) * (M₀ : ℤ) := by unfold K; push_cast; ring
      have ha1Z : (1 : ℤ) ≤ (ab.1 : ℤ) := by omega
      have ha2Z : (ab.1 : ℤ) + 2 ≤ (n : ℤ) := by omega
      have hb1Z : (1 : ℤ) ≤ (ab.2 : ℤ) := by omega
      have hb2Z : (ab.2 : ℤ) + 2 ≤ (n : ℤ) := by omega
      have hqZ1 : (1 : ℤ) ≤ (q : ℤ) := by omega
      have hMZ1 : (1 : ℤ) ≤ (M₀ : ℤ) := by omega
      have hnZ3 : (3 : ℤ) ≤ (n : ℤ) := by omega
      have hab1_ge : (q : ℤ) ≤ (ab.1 : ℤ) * (q : ℤ) := by nlinarith
      have hab2_ge : (M₀ : ℤ) ≤ (ab.2 : ℤ) * (M₀ : ℤ) := by nlinarith
      have hnq_K : (n : ℤ) * (q : ℤ) ≤ (K : ℤ) := by rw [hK_eq]; nlinarith
      have hnM_K : (n : ℤ) * (M₀ : ℤ) ≤ (K : ℤ) := by rw [hK_eq]; nlinarith
      have h1 : (ab.1 : ℤ) * (q : ℤ) + (q : ℤ) + 1 ≤ (K : ℤ) := by nlinarith
      have h2 : (ab.2 : ℤ) * (M₀ : ℤ) + (M₀ : ℤ) + 1 ≤ (K : ℤ) := by nlinarith
      constructor
      · rw [mem_boxSites]; dsimp only [f, shiftPer]; omega
      · rw [mem_boxSites]; dsimp only [shiftPer]; omega
    have hterm_nn : ∀ i ∈ boxSites ω 0 (K : ℤ) 0 (K : ℤ),
        0 ≤ ((upContacts ω i).map (fun p =>
          if p.1 ∈ boxSites ω 0 (K : ℤ) 0 (K : ℤ) then p.2 * edgeStretch ω vs i p.1 else 0)).sum := by
      intro i _
      apply list_sum_nonneg_of
      intro p hp
      split_ifs
      · exact mul_nonneg (by linarith [(mem_upContacts_isContact hp).2.1]) (edgeStretch_nonneg_of_flex hflex hp)
      · exact le_rfl
    have hterm_ge : ∀ ab ∈ Idx,
        δ ≤ ((upContacts ω (f ab)).map (fun p =>
          if p.1 ∈ boxSites ω 0 (K : ℤ) 0 (K : ℤ) then p.2 * edgeStretch ω vs (f ab) p.1 else 0)).sum := by
      intro ab hab
      set j_ab : Site ω := shiftPer hper j' (ab.1 : ℤ) ((ab.2 : ℤ) * (M₀ : ℤ))
      have hmem_up : (j_ab, w₀) ∈ upContacts ω (f ab) :=
        shiftPer_upContacts hper (ab.1 : ℤ) ((ab.2 : ℤ) * (M₀ : ℤ)) hw'
      have hge := single_le_list_sum (upContacts ω (f ab))
        (fun p => if p.1 ∈ boxSites ω 0 (K : ℤ) 0 (K : ℤ) then p.2 * edgeStretch ω vs (f ab) p.1 else 0)
        (fun p hp => by
          split_ifs
          · exact mul_nonneg (by linarith [(mem_upContacts_isContact hp).2.1]) (edgeStretch_nonneg_of_flex hflex hp)
          · exact le_rfl)
        hmem_up
      have hj_mem : j_ab ∈ boxSites ω 0 (K : ℤ) 0 (K : ℤ) := (hf_mem ab hab).2
      simp only [hj_mem, ↓reduceIte] at hge
      have heq : w₀ * edgeStretch ω vs (f ab) j_ab = δ := by
        dsimp only [f, j_ab, δ]
        rw [hstretch_shift (ab.1 : ℤ) (ab.2 : ℤ)]
      linarith only [hge, heq]
    have hsub : Idx.image f ⊆ boxSites ω 0 (K : ℤ) 0 (K : ℤ) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨ab, hab, rfl⟩
      exact (hf_mem ab hab).1
    have hsum_ge : ((Idx.card : ℝ)) * δ ≤
        ∑ i ∈ boxSites ω 0 (K : ℤ) 0 (K : ℤ), ((upContacts ω i).map (fun p =>
          if p.1 ∈ boxSites ω 0 (K : ℤ) 0 (K : ℤ) then p.2 * edgeStretch ω vs i p.1 else 0)).sum := by
      calc (Idx.card : ℝ) * δ
          = ∑ _ab ∈ Idx, δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ab ∈ Idx, ((upContacts ω (f ab)).map (fun p =>
              if p.1 ∈ boxSites ω 0 (K : ℤ) 0 (K : ℤ) then p.2 * edgeStretch ω vs (f ab) p.1 else 0)).sum :=
            Finset.sum_le_sum hterm_ge
        _ = ∑ i ∈ Idx.image f, ((upContacts ω i).map (fun p =>
              if p.1 ∈ boxSites ω 0 (K : ℤ) 0 (K : ℤ) then p.2 * edgeStretch ω vs i p.1 else 0)).sum := by
            rw [Finset.sum_image hf_inj]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hterm_nn i hi)
    have hcard : (Idx.card : ℝ) = ((n : ℝ) - 2) ^ 2 := by
      have hc : Idx.card = (n - 2) * (n - 2) := by
        simp only [Idx, Finset.card_product, Nat.card_Ico, show n - 1 - 1 = n - 2 by omega]
      rw [hc, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
    have hcomb : ((n : ℝ) - 2) ^ 2 * δ ≤ C * ((n : ℝ) * (q : ℝ) * (M₀ : ℝ)) := by
      have hKr : (K : ℝ) = (n : ℝ) * (q : ℝ) * (M₀ : ℝ) := by unfold K; push_cast; ring
      rw [hcard] at hsum_ge
      rw [hKr] at hbox_le
      linarith only [hsum_ge, hbox_le]
    have hCmul : C * (q : ℝ) * (M₀ : ℝ) < ((n : ℝ) - 10) * δ := by
      have := (div_lt_iff₀ hδ).mp (show C * (q : ℝ) * (M₀ : ℝ) / δ < (n : ℝ) - 10 by linarith only [hn])
      linarith only [this]
    have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hquad : (n : ℝ) * ((n : ℝ) - 10) < ((n : ℝ) - 2) ^ 2 := by nlinarith only [hnr]
    nlinarith only [hcomb, hCmul, hquad, hnr, hδ]
  -- Step 3: Exact global bar rigidity forces `v(p) = θ J p + c`, and periodicity pins `A = θ J`, `u ≡ c`
  obtain ⟨θ, c, hrig⟩ := sigma7_barRigid ω v hflex hzero
  have hu_form : ∀ i : Site ω,
      u (sitePos ω i) = vsub (vadd (vsmul θ (rot90 (sitePos ω i))) c) (A.mulVec (sitePos ω i)) := by
    intro i
    have h := hrig i
    unfold v at h
    unfold vadd at h
    unfold vadd vsub
    ext <;> dsimp at h ⊢
    · linarith [congrArg Prod.fst h]
    · linarith [congrArg Prod.snd h]
  have hH6 : 0 < blockH (ω 0) := by have := blockH_ge_six (ω 0); omega
  let s0 : Site ω := ⟨0, false, 0, hH6, 0⟩
  let sX : Site ω := shiftHorz s0 (M₀ : ℤ)
  let sY : Site ω := shiftPer hper s0 1 0
  have hML_pos : (0 : ℝ) < (M₀ : ℝ) * L := mul_pos (by exact_mod_cast hM₀) L_pos
  have hHq_pos : 0 < blockBaseY ω (q : ℤ) := by
    have h1 := blockBaseY_add_nat_ge ω 0 q
    have h0 : blockBaseY ω 0 = 0 := rfl
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have := hA_pos
    simp only [zero_add, h0] at h1
    nlinarith
  have huX_eq : u (sitePos ω sX) = u (sitePos ω s0) := by
    simpa [sX] using u_shiftHorz huX 1 s0
  have huY_eq : u (sitePos ω sY) = u (sitePos ω s0) := by
    simpa [sY] using u_shiftPer hper huX huY 1 0 s0
  have hposX : sitePos ω sX = vadd (sitePos ω s0) ((M₀ : ℝ) * L, 0) := by
    simpa [sX, shiftHorz] using sitePos_horz_add ω s0 (M₀ : ℤ)
  have hposY : sitePos ω sY = vadd (sitePos ω s0) (0, blockBaseY ω (q : ℤ)) := by
    simpa [sY] using sitePos_shiftPer hper s0 1 0
  rw [hu_form sX, hu_form s0, hposX] at huX_eq
  rw [hu_form sY, hu_form s0, hposY] at huY_eq
  unfold vsub vadd vsmul rot90 Mat2.mulVec at huX_eq huY_eq
  have hx1 := congrArg Prod.fst huX_eq
  have hx2 := congrArg Prod.snd huX_eq
  have hy1 := congrArg Prod.fst huY_eq
  have hy2 := congrArg Prod.snd huY_eq
  dsimp at hx1 hx2 hy1 hy2
  have ha11 : A.a11 = 0 := by nlinarith
  have ha21 : A.a21 = θ := by nlinarith
  have ha12 : A.a12 = -θ := by nlinarith
  have ha22 : A.a22 = 0 := by nlinarith
  refine ⟨⟨ha11, ha22, by linarith⟩, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [hu_form i, hu_form j]
  unfold vsub vadd vsmul rot90 Mat2.mulVec
  rw [ha11, ha12, ha21, ha22]
  ext <;> dsimp <;> ring

/-! ### Part 2: Horizontally Periodic, Vertically Decaying Strict Jamming -/

set_option maxHeartbeats 800000 in
/-- **Horizontally periodic, vertically decaying strict jamming** for every `Σ7` twin-slab packing
(including aperiodic stackings such as `omegaSub`).
For every `ω : ℤ → Bool` and horizontal repeat `M₀ ≥ 1`, any first-order flex `v(p) = A p + u(p)`
with `tr(A) ≤ 0`, horizontally `M₀ L`-periodic `u`, and `u(p) → 0` as `|p.2| → ∞` forces
`A + Aᵀ = 0` and `u ≡ 0` on `Sigma7Packing ω`. -/
theorem sigma7_decayingStrictlyJammed (ω : ℤ → Bool) (M₀ : ℕ) (hM₀ : 0 < M₀) :
    IsDecayingStrictlyJammed (Sigma7Packing ω) ((M₀ : ℝ) * L) := by
  intro A u htr huX huDec hflex
  set v : Vec2 → Vec2 := fun p => vadd (A.mulVec p) (u p)
  set vs : Site ω → Vec2 := fun s => v (sitePos ω s)
  have hMZ : (0 : ℤ) < (M₀ : ℤ) := by exact_mod_cast hM₀
  have hML_pos : (0 : ℝ) < (M₀ : ℝ) * L := mul_pos (by exact_mod_cast hM₀) L_pos
  -- Step 1: `u` is uniformly bounded on `Sigma7Packing ω`
  obtain ⟨Y₀, hY₀⟩ := huDec 1 one_pos
  have hK₀ : ∃ K₀ : ℕ, |Y₀| + 1 ≤ (K₀ : ℝ) * hA := by
    obtain ⟨K₀, hK⟩ := exists_nat_gt ((|Y₀| + 1) / hA)
    exact ⟨K₀, le_of_lt ((div_lt_iff₀ hA_pos).mp hK)⟩
  obtain ⟨K₀, hK₀⟩ := hK₀
  set D₀ : Finset (Site ω) := boxSites ω (-(K₀ : ℤ) - 1) ((K₀ : ℤ) + 1) 0 (M₀ : ℤ)
  set M : ℝ := 1 + ∑ s ∈ D₀, normSq (u (sitePos ω s))
  have hM0 : 0 ≤ M := by
    have : 0 ≤ ∑ s ∈ D₀, normSq (u (sitePos ω s)) :=
      Finset.sum_nonneg (fun s _ => normSq_nonneg _)
    linarith
  have hu_bound : ∀ p ∈ Sigma7Packing ω, normSq (u p) ≤ M := by
    rintro _ ⟨i, rfl⟩
    by_cases hfar : Y₀ ≤ |(sitePos ω i).2|
    · have h1 := hY₀ (sitePos ω i) ⟨i, rfl⟩ hfar
      have h2 : 0 ≤ ∑ s ∈ D₀, normSq (u (sitePos ω s)) :=
        Finset.sum_nonneg (fun s _ => normSq_nonneg _)
      linarith
    · push Not at hfar
      have hy := sitePos_y_bounds ω i
      have hblk_hi : i.blk < (K₀ : ℤ) + 1 := by
        by_contra hc; push Not at hc
        have h1 : blockBaseY ω (K₀ : ℤ) ≤ blockBaseY ω i.blk := blockBaseY_mono ω (by omega)
        have h2 := blockBaseY_add_nat_ge ω 0 K₀
        simp only [zero_add, show blockBaseY ω 0 = 0 from rfl] at h2
        have : Y₀ ≤ |(sitePos ω i).2| := by
          have : 0 ≤ (sitePos ω i).2 := by linarith [abs_nonneg Y₀]
          rw [abs_of_nonneg this]
          linarith [le_abs_self Y₀]
        linarith
      have hblk_lo : -(K₀ : ℤ) - 1 ≤ i.blk := by
        by_contra hc; push Not at hc
        have h1 : blockBaseY ω (i.blk + 1) ≤ blockBaseY ω (-(K₀ : ℤ)) := blockBaseY_mono ω (by omega)
        have h2 := blockBaseY_add_nat_ge ω (-(K₀ : ℤ)) K₀
        have e0 : -(K₀ : ℤ) + (K₀ : ℤ) = 0 := by ring
        rw [e0, show blockBaseY ω 0 = 0 from rfl] at h2
        have hneg : (sitePos ω i).2 ≤ -(K₀ : ℝ) * hA := by linarith
        have : Y₀ ≤ |(sitePos ω i).2| := by
          have hpos : (K₀ : ℝ) * hA ≤ -(sitePos ω i).2 := by linarith
          have hnn : 0 ≤ -(sitePos ω i).2 := by linarith [abs_nonneg Y₀]
          rw [← abs_neg, abs_of_nonneg hnn]
          linarith [le_abs_self Y₀]
        linarith
      set d : ℤ := -(i.horz / (M₀ : ℤ))
      set i' : Site ω := shiftHorz i (d * (M₀ : ℤ))
      have hi'_mem : i' ∈ D₀ := by
        rw [mem_boxSites]; dsimp only [i', shiftHorz, d]
        have h3 := Int.emod_nonneg i.horz (ne_of_gt hMZ)
        have h4 := Int.emod_lt_of_pos i.horz hMZ
        have hd2 := Int.ediv_mul_add_emod i.horz (M₀ : ℤ)
        have e2 : i.horz + -(i.horz / (M₀ : ℤ)) * (M₀ : ℤ) = i.horz % (M₀ : ℤ) := by linarith
        omega
      have hu_eq : u (sitePos ω i) = u (sitePos ω i') := (u_shiftHorz huX d i).symm
      rw [hu_eq]
      have hle := Finset.single_le_sum (fun s _ => normSq_nonneg (u (sitePos ω s))) hi'_mem
      linarith
  -- Step 2: Global strict jamming already forces `A` skew-symmetric (`dot e (A e) = 0`)
  have hAskew : A.isSkewSymm := sigma7_globallyStrictlyJammed ω A u M htr hu_bound hflex
  have hA_quad : ∀ e : Vec2, dot e (A.mulVec e) = 0 := by
    intro e
    rcases hAskew with ⟨h11, h22, h12⟩
    unfold dot Mat2.mulVec
    rw [h11, h22]; dsimp; linear_combination e.1 * e.2 * h12
  have hstretch_eq_u : ∀ (i j : Site ω),
      edgeStretch ω vs i j = dot (vsub (sitePos ω j) (sitePos ω i)) (vsub (u (sitePos ω j)) (u (sitePos ω i))) := by
    intro i j
    unfold edgeStretch vs v
    have hq := hA_quad (vsub (sitePos ω j) (sitePos ω i))
    unfold dot vsub Mat2.mulVec at hq
    unfold dot vadd vsub Mat2.mulVec
    dsimp at hq ⊢
    linarith
  -- Step 3: Every active contact has exact zero stretch via `finset_work_boundary` on wide slabs
  have hzero : ∀ (i₀ j₀ : Site ω) (w₀ : ℝ), (j₀, w₀) ∈ upContacts ω i₀ →
      edgeStretch ω vs i₀ j₀ = 0 := by
    intro i₀ j₀ w₀ hw₀
    have hst_nn : 0 ≤ edgeStretch ω vs i₀ j₀ := edgeStretch_nonneg_of_flex hflex hw₀
    have hw_ge : (1 : ℝ) / 2 ≤ w₀ := (mem_upContacts_isContact hw₀).2.1
    by_contra hne
    have hst_pos : 0 < edgeStretch ω vs i₀ j₀ := lt_of_le_of_ne hst_nn (Ne.symm hne)
    set δ : ℝ := w₀ * edgeStretch ω vs i₀ j₀
    have hδ : 0 < δ := mul_pos (by linarith) hst_pos
    -- Choose top/bottom decay threshold `ε₀ > 0` with `1080 * M₀ * ε₀ < δ / 2`
    set ε₀ : ℝ := δ / (4000 * (M₀ : ℝ))
    have hε₀ : 0 < ε₀ := by
      have : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
      positivity
    obtain ⟨Y₁, hY₁⟩ := huDec (ε₀ ^ 2) (sq_pos_of_pos hε₀)
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((|Y₁| + 1) / hA)
    have hK₁' : |Y₁| + 1 ≤ (K₁ : ℝ) * hA := le_of_lt ((div_lt_iff₀ hA_pos).mp hK₁)
    set a : ℤ := min (i₀.blk - 1) (-(K₁ : ℤ) - 1)
    set b : ℤ := max (i₀.blk + 2) ((K₁ : ℤ) + 1)
    have hab : a < b := by omega
    have ha_far : ∀ s : Site ω, s.blk = a → normSq (u (sitePos ω s)) ≤ ε₀ ^ 2 := by
      intro s hs
      apply hY₁ (sitePos ω s) ⟨s, rfl⟩
      have hy := sitePos_y_bounds ω s
      rw [hs] at hy
      have h1 : blockBaseY ω (a + 1) ≤ blockBaseY ω (-(K₁ : ℤ)) := blockBaseY_mono ω (by omega)
      have h2 := blockBaseY_add_nat_ge ω (-(K₁ : ℤ)) K₁
      have e0 : -(K₁ : ℤ) + (K₁ : ℤ) = 0 := by ring
      rw [e0, show blockBaseY ω 0 = 0 from rfl] at h2
      have hneg : (K₁ : ℝ) * hA ≤ -(sitePos ω s).2 := by linarith
      have hnn : 0 ≤ -(sitePos ω s).2 := by linarith [abs_nonneg Y₁]
      rw [← abs_neg, abs_of_nonneg hnn]
      linarith [le_abs_self Y₁]
    have hb_far : ∀ s : Site ω, s.blk = b - 1 → normSq (u (sitePos ω s)) ≤ ε₀ ^ 2 := by
      intro s hs
      apply hY₁ (sitePos ω s) ⟨s, rfl⟩
      have hy := sitePos_y_bounds ω s
      rw [hs] at hy
      have h1 : blockBaseY ω (K₁ : ℤ) ≤ blockBaseY ω (b - 1) := blockBaseY_mono ω (by omega)
      have h2 := blockBaseY_add_nat_ge ω 0 K₁
      simp only [zero_add, show blockBaseY ω 0 = 0 from rfl] at h2
      have hnn : 0 ≤ (sitePos ω s).2 := by linarith [abs_nonneg Y₁]
      rw [abs_of_nonneg hnn]
      linarith [le_abs_self Y₁]
    -- Shift `(i₀, j₀)` horizontally into `[0, M₀)`
    set d₀ : ℤ := -(i₀.horz / (M₀ : ℤ))
    set i' : Site ω := shiftHorz i₀ (d₀ * (M₀ : ℤ))
    set j' : Site ω := shiftHorz j₀ (d₀ * (M₀ : ℤ))
    have hw' : (j', w₀) ∈ upContacts ω i' := shiftHorz_upContacts (d₀ * (M₀ : ℤ)) hw₀
    have hi'_horz : 0 ≤ i'.horz ∧ i'.horz < (M₀ : ℤ) := by
      dsimp only [i', shiftHorz, d₀]
      have h3 := Int.emod_nonneg i₀.horz (ne_of_gt hMZ)
      have h4 := Int.emod_lt_of_pos i₀.horz hMZ
      have hd2 := Int.ediv_mul_add_emod i₀.horz (M₀ : ℤ)
      have e2 : i₀.horz + -(i₀.horz / (M₀ : ℤ)) * (M₀ : ℤ) = i₀.horz % (M₀ : ℤ) := by linarith
      omega
    have hstep_j' := upContacts_step_bounds hw'
    -- Bound on a single site's boundary contribution given `normSq (u (sitePos ω s)) ≤ r^2`
    have hsite_bnd : ∀ (S : Finset (Site ω)) (s : Site ω) (r : ℝ), 0 ≤ r →
        normSq (u (sitePos ω s)) ≤ r ^ 2 →
        ((upContacts ω s).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω s)) (u (sitePos ω s)))).sum +
        ((downContacts ω s).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω s)) (u (sitePos ω s)))).sum ≤
        30 * r := by
      intro S s r hr hus
      have hw_le3 : ∀ w : ℝ, w ≤ 7 * s2 / 4 → w ≤ 3 := by
        intro w hw; linarith [s2_bounds.2]
      have hup_le : ((upContacts ω s).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω s)) (u (sitePos ω s)))).sum ≤ 15 * r := by
        have h1 := list_sum_le_card_mul (upContacts ω s)
          (fun p => if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω s)) (u (sitePos ω s)))
          (3 * r) (fun p hp => by
            split_ifs
            · positivity
            · have hc := mem_upContacts_isContact hp
              have hunit : normSq (vsub (sitePos ω p.1) (sitePos ω s)) = 1 := by
                have hds := hc.1.2.2
                unfold distSq at hds
                unfold vsub normSq dot at hds ⊢
                linarith
              have hdot := (abs_le.mp (abs_dot_le_of_unit hunit hr hus)).2
              have hw1 : 0 ≤ p.2 := by linarith [hc.2.1]
              have hw2 : p.2 ≤ 3 := hw_le3 p.2 hc.2.2
              nlinarith [abs_dot_le_of_unit hunit hr hus])
        have hlen : ((upContacts ω s).length : ℝ) ≤ 5 := by exact_mod_cast upContacts_length_le ω s
        nlinarith
      have hdn_le : ((downContacts ω s).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω s)) (u (sitePos ω s)))).sum ≤ 15 * r := by
        have h1 := list_sum_le_card_mul (downContacts ω s)
          (fun p => if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω s)) (u (sitePos ω s)))
          (3 * r) (fun p hp => by
            split_ifs
            · positivity
            · have hc := mem_downContacts_isContact hp
              have hunit : normSq (vsub (sitePos ω p.1) (sitePos ω s)) = 1 := by
                have hds := hc.1.2.2
                unfold distSq at hds
                unfold vsub normSq dot at hds ⊢
                linarith
              have hdot := (abs_le.mp (abs_dot_le_of_unit hunit hr hus)).2
              have hw1 : 0 ≤ p.2 := by linarith [hc.2.1]
              have hw2 : p.2 ≤ 3 := hw_le3 p.2 hc.2.2
              nlinarith [abs_dot_le_of_unit hunit hr hus])
        have hlen : ((downContacts ω s).length : ℝ) ≤ 5 := by exact_mod_cast downContacts_length_le ω s
        nlinarith
      linarith
    -- Pick a large horizontal repeat count `N`
    set rM : ℝ := Real.sqrt M
    have hrM0 : 0 ≤ rM := Real.sqrt_nonneg M
    have hrM_sq : ∀ s : Site ω, normSq (u (sitePos ω s)) ≤ rM ^ 2 := by
      intro s; rw [Real.sq_sqrt hM0]; exact hu_bound _ ⟨s, rfl⟩
    set C_lr : ℝ := 2 * (((b - a).toNat : ℝ)) * (540 * rM)
    have hClr0 : 0 ≤ C_lr := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt ((C_lr + 2 * δ) / (δ / 2) + 5)
    have hN3 : 3 ≤ N := by
      have : (0 : ℝ) ≤ (C_lr + 2 * δ) / (δ / 2) := by positivity
      have : (5 : ℝ) < (N : ℝ) := by linarith
      have : 5 < N := by exact_mod_cast this
      omega
    set S : Finset (Site ω) := boxSites ω a b 0 ((N : ℤ) * (M₀ : ℤ))
    have hwb := finset_work_boundary ω S (fun s => u (sitePos ω s))
    -- Upper bound RHS of `finset_work_boundary`
    have hrhs_le :
        (∑ i ∈ S, ((upContacts ω i).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (u (sitePos ω i)))).sum) +
        (∑ i ∈ S, ((downContacts ω i).map (fun p =>
          if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (u (sitePos ω i)))).sum) ≤
        1080 * (N : ℝ) * (M₀ : ℝ) * ε₀ + C_lr := by
      rw [← Finset.sum_add_distrib]
      rw [sum_boxSites]
      -- Each cell `(n, m)` contributes `≤ 540 * ε₀` if `n = a ∨ n = b - 1`, `≤ 540 * rM` if `m = 0 ∨ m = N*M₀ - 1`, else `0`
      have hcell : ∀ n ∈ Finset.Ico a b, ∀ m ∈ Finset.Ico (0 : ℤ) ((N : ℤ) * (M₀ : ℤ)),
          ((blockCellSites ω n m).map (fun i =>
            ((upContacts ω i).map (fun p =>
              if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (u (sitePos ω i)))).sum +
            ((downContacts ω i).map (fun p =>
              if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (u (sitePos ω i)))).sum)).sum ≤
          (if n = a ∨ n = b - 1 then 540 * ε₀ else 0) +
          (if m = 0 ∨ m = (N : ℤ) * (M₀ : ℤ) - 1 then 540 * rM else 0) := by
        intro n hn m hm
        simp only [Finset.mem_Ico] at hn hm
        by_cases htb : n = a ∨ n = b - 1
        · simp only [htb, ↓reduceIte]
          have h1 := list_sum_le_card_mul (blockCellSites ω n m) _ (30 * ε₀) (fun i hi => by
            have hbi := (mem_blockCellSites_iff ω n m i).mp hi
            apply hsite_bnd S i ε₀ hε₀.le
            rcases htb with rfl | rfl
            · exact ha_far i hbi.1
            · exact hb_far i hbi.1)
          have hlen : ((blockCellSites ω n m).length : ℝ) ≤ 18 := by
            exact_mod_cast blockCellSites_length_le ω n m
          have h2 : (0 : ℝ) ≤ if m = 0 ∨ m = (N : ℤ) * (M₀ : ℤ) - 1 then 540 * rM else 0 := by
            split_ifs <;> positivity
          nlinarith
        · simp only [htb, ↓reduceIte, zero_add]
          by_cases hlr : m = 0 ∨ m = (N : ℤ) * (M₀ : ℤ) - 1
          · simp only [hlr, ↓reduceIte]
            have h1 := list_sum_le_card_mul (blockCellSites ω n m) _ (30 * rM) (fun i _ =>
              hsite_bnd S i rM hrM0 (hrM_sq i))
            have hlen : ((blockCellSites ω n m).length : ℝ) ≤ 18 := by
              exact_mod_cast blockCellSites_length_le ω n m
            nlinarith
          · simp only [hlr, ↓reduceIte]
            have h1 := list_sum_le_card_mul (blockCellSites ω n m)
              (fun i =>
                ((upContacts ω i).map (fun p =>
                  if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (u (sitePos ω i)))).sum +
                ((downContacts ω i).map (fun p =>
                  if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (u (sitePos ω i)))).sum)
              0 (fun i hi => by
              have hbi := (mem_blockCellSites_iff ω n m i).mp hi
              have hup0 : ((upContacts ω i).map (fun p =>
                  if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (u (sitePos ω i)))).sum = 0 := by
                apply list_sum_eq_zero_of
                intro p hp
                have hmem : p.1 ∈ S := by
                  have hst := upContacts_step_bounds hp
                  rw [mem_boxSites]; omega
                simp only [hmem, ↓reduceIte]
              have hdn0 : ((downContacts ω i).map (fun p =>
                  if p.1 ∈ S then 0 else p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i)) (u (sitePos ω i)))).sum = 0 := by
                apply list_sum_eq_zero_of
                intro p hp
                have hmem : p.1 ∈ S := by
                  have hst := downContacts_step_bounds hp
                  rw [mem_boxSites]; omega
                simp only [hmem, ↓reduceIte]
              linarith only [hup0, hdn0])
            rw [mul_zero] at h1
            exact h1
      have htot := Finset.sum_le_sum (fun n hn => Finset.sum_le_sum (fun m hm => hcell n hn m hm))
      simp only [Finset.sum_add_distrib] at htot
      -- Evaluate the two boundary sums
      have hsum_tb :
          (∑ n ∈ Finset.Ico a b, ∑ _m ∈ Finset.Ico (0 : ℤ) ((N : ℤ) * (M₀ : ℤ)),
            (if n = a ∨ n = b - 1 then 540 * ε₀ else 0)) ≤
          1080 * (N : ℝ) * (M₀ : ℝ) * ε₀ := by
        have hNM_nn : 0 ≤ (N : ℤ) * (M₀ : ℤ) := by positivity
        have hcard_m : ((Finset.Ico (0 : ℤ) ((N : ℤ) * (M₀ : ℤ))).card : ℝ) = (N : ℝ) * (M₀ : ℝ) := by
          rw [Int.card_Ico, sub_zero]
          have htoNat : (((N : ℤ) * (M₀ : ℤ)).toNat : ℤ) = (N : ℤ) * (M₀ : ℤ) := Int.toNat_of_nonneg hNM_nn
          have h1 : ((((N : ℤ) * (M₀ : ℤ)).toNat : ℕ) : ℝ) = (((N : ℤ) * (M₀ : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast htoNat
          rw [h1]; push_cast; ring
        have h1 : ∑ n ∈ Finset.Ico a b, ∑ _m ∈ Finset.Ico (0 : ℤ) ((N : ℤ) * (M₀ : ℤ)),
              (if n = a ∨ n = b - 1 then 540 * ε₀ else 0) =
            (((Finset.Ico a b).filter (fun n => n = a ∨ n = b - 1)).card : ℝ) *
              (((Finset.Ico (0 : ℤ) ((N : ℤ) * (M₀ : ℤ))).card : ℝ) * (540 * ε₀)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_ite]
          ring
        rw [h1, hcard_m]
        have hfc : ((Finset.Ico a b).filter (fun n => n = a ∨ n = b - 1)).card ≤ 2 := by
          have hsub : (Finset.Ico a b).filter (fun n => n = a ∨ n = b - 1) ⊆ ({a, b - 1} : Finset ℤ) := by
            intro x hx; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; exact hx.2
          exact le_trans (Finset.card_le_card hsub) (by exact le_trans (Finset.card_insert_le _ _) (by simp))
        have hfcr : (((Finset.Ico a b).filter (fun n => n = a ∨ n = b - 1)).card : ℝ) ≤ 2 := by
          exact_mod_cast hfc
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ (N : ℝ) * (M₀ : ℝ) by positivity) (by linarith : 0 ≤ 540 * ε₀)]
      have hsum_lr :
          (∑ _n ∈ Finset.Ico a b, ∑ m ∈ Finset.Ico (0 : ℤ) ((N : ℤ) * (M₀ : ℤ)),
            (if m = 0 ∨ m = (N : ℤ) * (M₀ : ℤ) - 1 then 540 * rM else 0)) ≤ C_lr := by
        have h1 : ∑ _n ∈ Finset.Ico a b, ∑ m ∈ Finset.Ico (0 : ℤ) ((N : ℤ) * (M₀ : ℤ)),
              (if m = 0 ∨ m = (N : ℤ) * (M₀ : ℤ) - 1 then 540 * rM else 0) =
            ((Finset.Ico a b).card : ℝ) *
              ((((Finset.Ico (0 : ℤ) ((N : ℤ) * (M₀ : ℤ))).filter
                (fun m => m = 0 ∨ m = (N : ℤ) * (M₀ : ℤ) - 1)).card : ℝ) * (540 * rM)) := by
          simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rw [h1, Int.card_Ico]
        have hfc : ((Finset.Ico (0 : ℤ) ((N : ℤ) * (M₀ : ℤ))).filter
            (fun m => m = 0 ∨ m = (N : ℤ) * (M₀ : ℤ) - 1)).card ≤ 2 := by
          have hsub : (Finset.Ico (0 : ℤ) ((N : ℤ) * (M₀ : ℤ))).filter
              (fun m => m = 0 ∨ m = (N : ℤ) * (M₀ : ℤ) - 1) ⊆ ({0, (N : ℤ) * (M₀ : ℤ) - 1} : Finset ℤ) := by
            intro x hx; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; exact hx.2
          exact le_trans (Finset.card_le_card hsub) (by exact le_trans (Finset.card_insert_le _ _) (by simp))
        have hfcr : (((Finset.Ico (0 : ℤ) ((N : ℤ) * (M₀ : ℤ))).filter
            (fun m => m = 0 ∨ m = (N : ℤ) * (M₀ : ℤ) - 1)).card : ℝ) ≤ 2 := by
          exact_mod_cast hfc
        unfold C_lr
        have hnn : 0 ≤ (((b - a).toNat : ℝ)) * (540 * rM) := by positivity
        nlinarith
      linarith
    -- Lower bound LHS of `finset_work_boundary` via `N - 2` horizontal copies of `(i', j')`
    have hlhs_ge : ((N : ℝ) - 2) * δ ≤
        ∑ i ∈ S, ((upContacts ω i).map (fun p =>
          if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
            (vsub (u (sitePos ω p.1)) (u (sitePos ω i))) else 0)).sum := by
      set Idx : Finset ℕ := Finset.Ico 1 (N - 1)
      let f : ℕ → Site ω := fun t => shiftHorz i' ((t : ℤ) * (M₀ : ℤ))
      have hf_inj : Set.InjOn f (Idx : Set ℕ) := by
        intro t₁ _ t₂ _ heq
        have hhorz := congrArg Site.horz heq
        dsimp only [f, shiftHorz] at hhorz
        have : (t₁ : ℤ) = (t₂ : ℤ) := by nlinarith
        exact_mod_cast this
      have hf_mem : ∀ t ∈ Idx, f t ∈ S ∧ shiftHorz j' ((t : ℤ) * (M₀ : ℤ)) ∈ S := by
        intro t ht
        simp only [Idx, Finset.mem_Ico] at ht
        have ht1Z : (1 : ℤ) ≤ (t : ℤ) := by omega
        have ht2Z : (t : ℤ) + 2 ≤ (N : ℤ) := by omega
        have hMZ1 : (1 : ℤ) ≤ (M₀ : ℤ) := by omega
        have h1 : (t : ℤ) * (M₀ : ℤ) + (M₀ : ℤ) + 1 ≤ (N : ℤ) * (M₀ : ℤ) := by nlinarith
        have h2 : (M₀ : ℤ) ≤ (t : ℤ) * (M₀ : ℤ) := by nlinarith
        have ha_le : a ≤ i₀.blk - 1 := min_le_left _ _
        have hb_ge : i₀.blk + 2 ≤ b := le_max_left _ _
        have hi'_blk : i'.blk = i₀.blk := rfl
        constructor
        · rw [mem_boxSites]; dsimp only [f, shiftHorz]; omega
        · rw [mem_boxSites]; dsimp only [shiftHorz]; omega
      have hterm_nn : ∀ i ∈ S, 0 ≤ ((upContacts ω i).map (fun p =>
          if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
            (vsub (u (sitePos ω p.1)) (u (sitePos ω i))) else 0)).sum := by
        intro i _
        apply list_sum_nonneg_of
        intro p hp
        split_ifs
        · rw [← hstretch_eq_u]
          exact mul_nonneg (by linarith [(mem_upContacts_isContact hp).2.1]) (edgeStretch_nonneg_of_flex hflex hp)
        · exact le_rfl
      have hterm_ge : ∀ t ∈ Idx,
          δ ≤ ((upContacts ω (f t)).map (fun p =>
            if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω (f t)))
              (vsub (u (sitePos ω p.1)) (u (sitePos ω (f t)))) else 0)).sum := by
        intro t ht
        set jt : Site ω := shiftHorz j' ((t : ℤ) * (M₀ : ℤ))
        have hmem_up : (jt, w₀) ∈ upContacts ω (f t) :=
          shiftHorz_upContacts ((t : ℤ) * (M₀ : ℤ)) hw'
        have hge := single_le_list_sum (upContacts ω (f t))
          (fun p => if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω (f t)))
            (vsub (u (sitePos ω p.1)) (u (sitePos ω (f t)))) else 0)
          (fun p hp => by
            split_ifs
            · rw [← hstretch_eq_u]
              exact mul_nonneg (by linarith [(mem_upContacts_isContact hp).2.1]) (edgeStretch_nonneg_of_flex hflex hp)
            · exact le_rfl)
          hmem_up
        have hjt_mem : jt ∈ S := (hf_mem t ht).2
        simp only [hjt_mem, ↓reduceIte] at hge
        have heq : w₀ * dot (vsub (sitePos ω jt) (sitePos ω (f t)))
            (vsub (u (sitePos ω jt)) (u (sitePos ω (f t)))) = δ := by
          dsimp only [f, jt, δ]
          rw [hstretch_eq_u]
          have hui : u (sitePos ω (shiftHorz i' ((t : ℤ) * (M₀ : ℤ)))) = u (sitePos ω i₀) := by
            rw [u_shiftHorz huX t i', u_shiftHorz huX d₀ i₀]
          have huj : u (sitePos ω (shiftHorz j' ((t : ℤ) * (M₀ : ℤ)))) = u (sitePos ω j₀) := by
            rw [u_shiftHorz huX t j', u_shiftHorz huX d₀ j₀]
          have hpi : sitePos ω (shiftHorz i' ((t : ℤ) * (M₀ : ℤ))) =
              vadd (sitePos ω i') ((((t : ℤ) * (M₀ : ℤ) : ℤ) : ℝ) * L, 0) :=
            sitePos_horz_add ω i' ((t : ℤ) * (M₀ : ℤ))
          have hpj : sitePos ω (shiftHorz j' ((t : ℤ) * (M₀ : ℤ))) =
              vadd (sitePos ω j') ((((t : ℤ) * (M₀ : ℤ) : ℤ) : ℝ) * L, 0) :=
            sitePos_horz_add ω j' ((t : ℤ) * (M₀ : ℤ))
          have hpi' : sitePos ω i' = vadd (sitePos ω i₀) (((d₀ * (M₀ : ℤ) : ℤ) : ℝ) * L, 0) :=
            sitePos_horz_add ω i₀ (d₀ * (M₀ : ℤ))
          have hpj' : sitePos ω j' = vadd (sitePos ω j₀) (((d₀ * (M₀ : ℤ) : ℤ) : ℝ) * L, 0) :=
            sitePos_horz_add ω j₀ (d₀ * (M₀ : ℤ))
          rw [hui, huj, hpi, hpj, hpi', hpj']
          unfold dot vadd vsub; ring
        linarith only [hge, heq]
      have hsub : Idx.image f ⊆ S := by
        intro s hs; rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩; exact (hf_mem t ht).1
      have hcard : (Idx.card : ℝ) = (N : ℝ) - 2 := by
        have hc : Idx.card = N - 2 := by simp only [Idx, Nat.card_Ico]; omega
        rw [hc, Nat.cast_sub (by omega : 2 ≤ N)]; push_cast; ring
      calc ((N : ℝ) - 2) * δ
          = (Idx.card : ℝ) * δ := by rw [hcard]
        _ = ∑ _t ∈ Idx, δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Idx, ((upContacts ω (f t)).map (fun p =>
              if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω (f t)))
                (vsub (u (sitePos ω p.1)) (u (sitePos ω (f t)))) else 0)).sum :=
            Finset.sum_le_sum hterm_ge
        _ = ∑ i ∈ Idx.image f, ((upContacts ω i).map (fun p =>
              if p.1 ∈ S then p.2 * dot (vsub (sitePos ω p.1) (sitePos ω i))
                (vsub (u (sitePos ω p.1)) (u (sitePos ω i))) else 0)).sum := by
            rw [Finset.sum_image hf_inj]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hterm_nn i hi)
    -- Contradiction from `(N - 2) * δ ≤ 1080 * N * M₀ * ε₀ + C_lr`
    have hε_val : 1080 * (N : ℝ) * (M₀ : ℝ) * ε₀ ≤ (N : ℝ) * (δ / 2) := by
      unfold ε₀
      have hM_ne : (M₀ : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM₀)
      have h1 : 1080 * (N : ℝ) * (M₀ : ℝ) * (δ / (4000 * (M₀ : ℝ))) = (N : ℝ) * (1080 / 4000 * δ) := by
        field_simp [hM_ne]
      rw [h1]
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have hN_big : C_lr + 2 * δ < (N : ℝ) * (δ / 2) := by
      have h1 : (C_lr + 2 * δ) / (δ / 2) < (N : ℝ) := by linarith only [hN]
      exact (div_lt_iff₀ (by linarith only [hδ] : 0 < δ / 2)).mp h1
    linarith only [hwb, hrhs_le, hlhs_ge, hε_val, hN_big]
  -- Step 4: Global bar rigidity forces `v(p) = θ J p + c`, then horizontal periodicity + vertical decay force `u ≡ 0`
  obtain ⟨θ, c, hrig⟩ := sigma7_barRigid ω v hflex hzero
  have hu_form : ∀ i : Site ω,
      u (sitePos ω i) = vsub (vadd (vsmul θ (rot90 (sitePos ω i))) c) (A.mulVec (sitePos ω i)) := by
    intro i
    have h := hrig i
    unfold v at h
    unfold vadd at h
    unfold vadd vsub
    ext <;> dsimp at h ⊢
    · linarith [congrArg Prod.fst h]
    · linarith [congrArg Prod.snd h]
  have hH6 : 0 < blockH (ω 0) := by have := blockH_ge_six (ω 0); omega
  let s0 : Site ω := ⟨0, false, 0, hH6, 0⟩
  let sX : Site ω := shiftHorz s0 (M₀ : ℤ)
  have huX_eq : u (sitePos ω sX) = u (sitePos ω s0) := by
    simpa [sX] using u_shiftHorz huX 1 s0
  have hposX : sitePos ω sX = vadd (sitePos ω s0) ((M₀ : ℝ) * L, 0) := by
    simpa [sX, shiftHorz] using sitePos_horz_add ω s0 (M₀ : ℤ)
  rw [hu_form sX, hu_form s0, hposX] at huX_eq
  unfold vsub vadd vsmul rot90 Mat2.mulVec at huX_eq
  have hx2 := congrArg Prod.snd huX_eq
  dsimp at hx2
  rcases hAskew with ⟨ha11, ha22, ha12_21⟩
  have hθ : θ = A.a21 := by nlinarith
  have ha12 : A.a12 = -θ := by linarith
  -- Now `u (sitePos ω i) = c` identically for all `i`, and `u → 0` as `|y| → ∞` forces `c = (0, 0)`
  have hu_const : ∀ i : Site ω, u (sitePos ω i) = c := by
    intro i
    rw [hu_form i]
    unfold vsub vadd vsmul rot90 Mat2.mulVec
    rw [ha11, ha22, ha12, ← hθ]
    ext <;> dsimp <;> ring
  have hc0 : c = (0, 0) := by
    by_contra hne
    have hnc : 0 < normSq c := by
      have hnn := normSq_nonneg c
      refine lt_of_le_of_ne hnn ?_
      intro h0
      exact hne ((normSq_eq_zero_iff c).mp h0.symm)
    obtain ⟨Yc, hYc⟩ := huDec (normSq c / 2) (by linarith)
    obtain ⟨K, hK⟩ := exists_nat_gt ((|Yc| + 1) / hA)
    have hK' : |Yc| + 1 ≤ (K : ℝ) * hA := le_of_lt ((div_lt_iff₀ hA_pos).mp hK)
    let sK : Site ω := ⟨(K : ℤ), false, 0, by have := blockH_ge_six (ω (K : ℤ)); omega, 0⟩
    have hy := sitePos_y_bounds ω sK
    have h2 := blockBaseY_add_nat_ge ω 0 K
    simp only [zero_add, show blockBaseY ω 0 = 0 from rfl] at h2
    have hfar : Yc ≤ |(sitePos ω sK).2| := by
      have hnn : 0 ≤ (sitePos ω sK).2 := by linarith [abs_nonneg Yc]
      rw [abs_of_nonneg hnn]
      linarith [le_abs_self Yc]
    have hle := hYc (sitePos ω sK) ⟨sK, rfl⟩ hfar
    rw [hu_const sK] at hle
    linarith
  refine ⟨⟨ha11, ha22, ha12_21⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [hu_const i, hc0]

end TorquatoStillinger
