module

public import TorquatoStillinger.Pisot.FibSubst

@[expose] public section


/-!
# The substitution `a ↦ aaaaab, b ↦ ab` and moments of its supertiles

Substitution matrix `[[5,1],[1,1]]`, eigenvalues `λ₁ = 3 + √5`, `λ₂ = 3 - √5` (Pisot,
`λ₁ λ₂ = 4`). Tile lengths are the left Perron–Frobenius vector `ℓ_a = 2 + √5`, `ℓ_b = 1`, so
`|σ(w)| = λ₁ |w|` exactly. One plane sits at the start of every tile; the plane density is
`ρ = 1/2 - √5/10`.

`momP j w = Σ_{planes p} p^j - ρ ∫_0^{|w|} t^j dt` is the `j`-th moment of the signed measure
"planes minus mean density" of the word `w` placed at `0`.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

def lamA : ℝ := 3 + s5
def lamB : ℝ := 3 - s5
def rhoP : ℝ := 1 / 2 - s5 / 10

def ellP : Bool → ℝ
  | false => 2 + s5
  | true => 1

def sigP : Bool → List Bool
  | false => [false, false, false, false, false, true]
  | true => [false, true]

def subP (w : List Bool) : List Bool := w.flatMap sigP

def subPN : ℕ → List Bool → List Bool
  | 0, w => w
  | k + 1, w => subPN k (subP w)

def lenP (w : List Bool) : ℝ := (w.map ellP).sum

def momP (j : ℕ) (w : List Bool) : ℝ :=
  ∑ i ∈ range w.length, lenP (w.take i) ^ j - rhoP * lenP w ^ (j + 1) / (j + 1)

/-! ### Words -/

lemma subP_append (u v : List Bool) : subP (u ++ v) = subP u ++ subP v := by
  unfold subP; simp [List.flatMap_append]

lemma subPN_append (k : ℕ) (u v : List Bool) : subPN k (u ++ v) = subPN k u ++ subPN k v := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih => simp only [subPN, subP_append, ih]

lemma subPN_succ_single (k : ℕ) (x : Bool) : subPN (k + 1) [x] = subPN k (sigP x) := by
  simp [subPN, subP]

lemma subPN_succ' (k : ℕ) (w : List Bool) : subPN (k + 1) w = subP (subPN k w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp only [subPN] at *; exact ih (subP w)

lemma subPN_add (i j : ℕ) (w : List Bool) : subPN (i + j) w = subPN i (subPN j w) := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih => rw [← add_assoc]; simp only [subPN]; exact ih (subP w)

lemma lenP_append (u v : List Bool) : lenP (u ++ v) = lenP u + lenP v := by
  unfold lenP; simp

lemma lenP_cons (x : Bool) (w : List Bool) : lenP (x :: w) = ellP x + lenP w := by
  unfold lenP; simp

lemma lenP_nil : lenP [] = 0 := by simp [lenP]

lemma lamA_lenP_sig (x : Bool) : lenP (sigP x) = lamA * ellP x := by
  have := s5_sq
  cases x <;> simp [lenP, sigP, ellP, lamA] <;> nlinarith

lemma lenP_subP (w : List Bool) : lenP (subP w) = lamA * lenP w := by
  induction w with
  | nil => simp [subP, lenP]
  | cons x w ih =>
    rw [show x :: w = [x] ++ w from rfl, subP_append, lenP_append, lenP_append, ih]
    have : subP [x] = sigP x := by simp [subP]
    rw [this, lamA_lenP_sig]; simp [lenP]; ring

lemma lenP_subPN (k : ℕ) (w : List Bool) : lenP (subPN k w) = lamA ^ k * lenP w := by
  induction k generalizing w with
  | zero => simp [subPN]
  | succ k ih => simp only [subPN]; rw [ih, lenP_subP]; ring

/-! ### Moments of concatenations -/

lemma sumP_take_append (f : ℝ → ℝ) (u v : List Bool) :
    ∑ i ∈ range (u ++ v).length, f (lenP ((u ++ v).take i)) =
      ∑ i ∈ range u.length, f (lenP (u.take i)) + ∑ i ∈ range v.length, f (lenP u + lenP (v.take i)) := by
  rw [List.length_append, sum_range_add]
  congr 1
  · apply sum_congr rfl; intro i hi
    rw [List.take_append_of_le_length (by have := mem_range.mp hi; omega)]
  · apply sum_congr rfl; intro i _
    rw [List.take_append, List.take_of_length_le (by omega), show u.length + i - u.length = i by omega,
      lenP_append]

lemma momP_zero_append (u v : List Bool) : momP 0 (u ++ v) = momP 0 u + momP 0 v := by
  unfold momP
  rw [sumP_take_append (fun t => t ^ 0), lenP_append]
  simp only [pow_zero, pow_one]; push_cast; ring

lemma momP_one_append (u v : List Bool) :
    momP 1 (u ++ v) = momP 1 u + (lenP u * momP 0 v + momP 1 v) := by
  unfold momP
  rw [sumP_take_append (fun t => t ^ 1), lenP_append]
  simp only [pow_one, pow_zero, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast; ring

lemma momP_two_append (u v : List Bool) :
    momP 2 (u ++ v) = momP 2 u + (lenP u ^ 2 * momP 0 v + 2 * lenP u * momP 1 v + momP 2 v) := by
  unfold momP
  rw [sumP_take_append (fun t => t ^ 2), lenP_append]
  have e : ∀ i ∈ range v.length, (lenP u + lenP (v.take i)) ^ 2 =
      lenP u ^ 2 + 2 * lenP u * lenP (v.take i) ^ 1 + lenP (v.take i) ^ 2 := fun i _ => by ring
  rw [sum_congr rfl e]
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, pow_zero]
  push_cast; ring

lemma momP_three_append (u v : List Bool) :
    momP 3 (u ++ v) = momP 3 u + (lenP u ^ 3 * momP 0 v + 3 * lenP u ^ 2 * momP 1 v +
      3 * lenP u * momP 2 v + momP 3 v) := by
  unfold momP
  rw [sumP_take_append (fun t => t ^ 3), lenP_append]
  have e : ∀ i ∈ range v.length, (lenP u + lenP (v.take i)) ^ 3 =
      lenP u ^ 3 + 3 * lenP u ^ 2 * lenP (v.take i) ^ 1 + 3 * lenP u * lenP (v.take i) ^ 2 +
        lenP (v.take i) ^ 3 := fun i _ => by ring
  rw [sum_congr rfl e]
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, pow_zero]
  push_cast; ring

/-! ### Single letters -/

lemma momP_single (j : ℕ) (x : Bool) :
    momP j [x] = (if j = 0 then 1 else 0) - rhoP * ellP x ^ (j + 1) / (j + 1) := by
  unfold momP
  simp only [List.length_singleton, range_one, sum_singleton, List.take_zero, lenP_nil]
  rw [show lenP [x] = ellP x by simp [lenP]]
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp
  · rw [zero_pow (by omega), if_neg (by omega)]

end

end TorquatoStillinger
