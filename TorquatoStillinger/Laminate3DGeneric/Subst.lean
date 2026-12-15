module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Generic-block `a ↦ a^5 b, b ↦ ab` substitution and vertical plane moments

This module sets up the substitution `σ : a ↦ a^5 b, b ↦ ab` (eigenvalues `λ₁ = 3 + √5`,
`λ₂ = 3 - √5`, `λ₁ λ₂ = 4`) for **arbitrary** positive block heights `ℓ_a, ℓ_b > 0` and
**arbitrary** finite lists of internal horizontal plane offsets `0 ≤ τ < ℓ_x` per block.

Each word `w : List Bool` (`false = a`, `true = b`) has total height `lenG D w` and plane
elevation list `planeOffs D w` (preserving multiplicity when multiple sphere orbits occupy the
same height inside a block, as in the 3D Σ7-twist FCC packing). Its `j`-th vertical moment is
`momG D j w = ∑_{h ∈ planeOffs D w} h^j`.
-/

namespace TorquatoStillinger.Generic3D

noncomputable section

/-- `√5`. -/
def s5 : ℝ := Real.sqrt 5

lemma s5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma s5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)

lemma s5_bounds : (223 / 100 : ℝ) < s5 ∧ s5 < 224 / 100 := by
  constructor
  · have h1 : ((223 / 100 : ℝ)) ^ 2 < 5 := by norm_num
    calc (223 / 100 : ℝ) = Real.sqrt ((223 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) h1
  · have h2 : (5 : ℝ) < ((224 / 100 : ℝ)) ^ 2 := by norm_num
    calc Real.sqrt 5 < Real.sqrt ((224 / 100 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h2
      _ = 224 / 100 := Real.sqrt_sq (by norm_num)

/-- Dominant eigenvalue `λ₁ = 3 + √5` of `a ↦ a^5 b, b ↦ ab`. -/
def lam1 : ℝ := 3 + s5

/-- Contracting Pisot eigenvalue `λ₂ = 3 - √5` (`λ₁ λ₂ = 4`, `0 < λ₂ < 1`). -/
def lam2 : ℝ := 3 - s5

lemma lam1_gt_five : (5 : ℝ) < lam1 := by unfold lam1; linarith [s5_bounds.1]
lemma lam1_pos : 0 < lam1 := by linarith [lam1_gt_five]
lemma lam2_pos : 0 < lam2 := by unfold lam2; linarith [s5_bounds.2]
lemma lam2_lt_one : lam2 < 1 := by unfold lam2; linarith [s5_bounds.1]
lemma lam1_mul_lam2 : lam1 * lam2 = 4 := by unfold lam1 lam2; nlinarith [s5_sq]

/-- Generic vertical data of two block types `a` (`false`) and `b` (`true`):
arbitrary positive heights `la, lb > 0` and finite lists of internal plane offsets
`τ ∈ [0, ℓ_x)` (repetitions allowed, e.g. 7 sphere orbits per FCC `{111}` layer). -/
structure BlockData where
  la : ℝ
  lb : ℝ
  hla : 0 < la
  hlb : 0 < lb
  offs : Bool → List ℝ
  hoffs : ∀ x, ∀ τ ∈ offs x, 0 ≤ τ ∧ τ < (if x then lb else la)

/-- Block height `ℓ(a) = D.la`, `ℓ(b) = D.lb`. -/
def ellG (D : BlockData) (x : Bool) : ℝ := if x then D.lb else D.la

lemma ellG_false (D : BlockData) : ellG D false = D.la := rfl
lemma ellG_true (D : BlockData) : ellG D true = D.lb := rfl
lemma ellG_pos (D : BlockData) (x : Bool) : 0 < ellG D x := by
  cases x <;> simp [ellG, D.hla, D.hlb]

/-- Level-0 block offset moments `m_j(x) = ∑_{τ ∈ D.offs x} τ^j`. -/
def m0G (D : BlockData) (x : Bool) : ℝ := ((D.offs x).length : ℝ)
def m1G (D : BlockData) (x : Bool) : ℝ := (D.offs x).sum
def m2G (D : BlockData) (x : Bool) : ℝ := ((D.offs x).map (fun τ => τ ^ 2)).sum

/-- Substitution `σ : a ↦ a^5 b, b ↦ ab` (`false = a`, `true = b`). -/
def sigG : Bool → List Bool
  | false => [false, false, false, false, false, true]
  | true => [false, true]

def subG (w : List Bool) : List Bool := w.flatMap sigG

def subGN : ℕ → List Bool → List Bool
  | 0, w => w
  | k + 1, w => subGN k (subG w)

/-- The 32-letter window word `σ²(a)`. -/
def VG : List Bool := subGN 2 [false]

/-- Total vertical height of a word `w`. -/
def lenG (D : BlockData) (w : List Bool) : ℝ := (w.map (ellG D)).sum

/-- List of all plane elevations inside a word `w` placed at elevation `0`. -/
def planeOffs (D : BlockData) : List Bool → List ℝ
  | [] => []
  | x :: w => D.offs x ++ (planeOffs D w).map (· + ellG D x)

/-- `j`-th vertical moment of all planes inside word `w` placed at elevation `0`. -/
def momG (D : BlockData) (j : ℕ) (w : List Bool) : ℝ :=
  ((planeOffs D w).map (fun h => h ^ j)).sum

/-! ### Basic word and substitution lemmas -/

lemma subG_append (u v : List Bool) : subG (u ++ v) = subG u ++ subG v := by
  unfold subG; simp [List.flatMap_append]

lemma subGN_append (k : ℕ) (u v : List Bool) : subGN k (u ++ v) = subGN k u ++ subGN k v := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih => simp only [subGN, subG_append, ih]

lemma subGN_succ_single (k : ℕ) (x : Bool) : subGN (k + 1) [x] = subGN k (sigG x) := by
  simp [subGN, subG]

lemma subGN_succ' (k : ℕ) (w : List Bool) : subGN (k + 1) w = subG (subGN k w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp only [subGN] at *; exact ih (subG w)

lemma subGN_add (i j : ℕ) (w : List Bool) : subGN (i + j) w = subGN i (subGN j w) := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih => rw [← add_assoc]; simp only [subGN]; exact ih (subG w)

lemma subGN_succ_false (K : ℕ) : subGN (K + 1) [false] =
    subGN K [false] ++ (subGN K [false] ++ (subGN K [false] ++ (subGN K [false] ++
      (subGN K [false] ++ subGN K [true])))) := by
  rw [subGN_succ_single]; simp only [sigG]
  rw [show [false, false, false, false, false, true] =
    [false] ++ ([false] ++ ([false] ++ ([false] ++ ([false] ++ [true])))) from rfl]
  simp only [subGN_append]

lemma subGN_succ_true (K : ℕ) : subGN (K + 1) [true] = subGN K [false] ++ subGN K [true] := by
  rw [subGN_succ_single]; simp only [sigG]
  rw [show [false, true] = [false] ++ [true] from rfl, subGN_append]

lemma lenG_nil (D : BlockData) : lenG D [] = 0 := by simp [lenG]
lemma lenG_cons (D : BlockData) (x : Bool) (w : List Bool) : lenG D (x :: w) = ellG D x + lenG D w := by
  simp [lenG]
lemma lenG_append (D : BlockData) (u v : List Bool) : lenG D (u ++ v) = lenG D u + lenG D v := by
  simp [lenG]
lemma lenG_singleton (D : BlockData) (x : Bool) : lenG D [x] = ellG D x := by simp [lenG]

lemma lenG_nonneg (D : BlockData) (w : List Bool) : 0 ≤ lenG D w := by
  induction w with
  | nil => simp [lenG]
  | cons x w ih => rw [lenG_cons]; linarith [ellG_pos D x]

lemma lenG_pos_of_ne_nil (D : BlockData) {w : List Bool} (hw : w ≠ []) : 0 < lenG D w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons x w => rw [lenG_cons]; linarith [ellG_pos D x, lenG_nonneg D w]

/-! ### Plane elevation lists and moment concatenation formulas -/

lemma planeOffs_nil (D : BlockData) : planeOffs D [] = [] := rfl

lemma planeOffs_singleton (D : BlockData) (x : Bool) : planeOffs D [x] = D.offs x := by
  simp [planeOffs]

lemma planeOffs_append (D : BlockData) (u v : List Bool) :
    planeOffs D (u ++ v) = planeOffs D u ++ (planeOffs D v).map (· + lenG D u) := by
  induction u with
  | nil => simp [planeOffs, lenG]
  | cons x u ih =>
    simp only [List.cons_append, planeOffs, ih, List.map_append, List.map_map, lenG_cons, List.append_assoc]
    congr 2
    apply List.map_congr_left
    intro h _; dsimp only [Function.comp_apply]; ring

lemma planeOffs_bounds (D : BlockData) (w : List Bool) :
    ∀ h ∈ planeOffs D w, 0 ≤ h ∧ h < lenG D w := by
  induction w with
  | nil => intro h hh; simp [planeOffs] at hh
  | cons x w ih =>
    intro h hh
    simp only [planeOffs, List.mem_append, List.mem_map] at hh
    rw [lenG_cons]
    rcases hh with hx | ⟨h', hh', rfl⟩
    · have hb := D.hoffs x h hx
      have hnn := lenG_nonneg D w
      exact ⟨hb.1, by unfold ellG; linarith⟩
    · have hb := ih h' hh'
      exact ⟨by linarith [ellG_pos D x], by linarith⟩

private lemma list_sum_map_const (l : List ℝ) (c : ℝ) : (l.map (fun _ => c)).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring

private lemma list_sum_map_add (l : List ℝ) (f g : ℝ → ℝ) :
    (l.map (fun h => f h + g h)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_mul (l : List ℝ) (c : ℝ) (f : ℝ → ℝ) :
    (l.map (fun h => c * f h)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma momG_zero_eq_length (D : BlockData) (w : List Bool) :
    momG D 0 w = ((planeOffs D w).length : ℝ) := by
  unfold momG
  simp only [pow_zero]
  rw [list_sum_map_const, mul_one]

lemma momG_single_zero (D : BlockData) (x : Bool) : momG D 0 [x] = m0G D x := by
  rw [momG_zero_eq_length, planeOffs_singleton]; rfl

lemma momG_single_one (D : BlockData) (x : Bool) : momG D 1 [x] = m1G D x := by
  unfold momG m1G; rw [planeOffs_singleton]; simp

lemma momG_single_two (D : BlockData) (x : Bool) : momG D 2 [x] = m2G D x := by
  unfold momG m2G; rw [planeOffs_singleton]

lemma momG_zero_append (D : BlockData) (u v : List Bool) :
    momG D 0 (u ++ v) = momG D 0 u + momG D 0 v := by
  rw [momG_zero_eq_length, momG_zero_eq_length, momG_zero_eq_length, planeOffs_append]
  simp only [List.length_append, List.length_map, Nat.cast_add]

lemma momG_one_append (D : BlockData) (u v : List Bool) :
    momG D 1 (u ++ v) = momG D 1 u + (lenG D u * momG D 0 v + momG D 1 v) := by
  unfold momG
  rw [planeOffs_append, List.map_append, List.sum_append, List.map_map]
  have hmap : ((planeOffs D v).map ((fun h : ℝ => h ^ 1) ∘ (· + lenG D u))).sum =
      ((planeOffs D v).map (fun x : ℝ => x ^ 1)).sum + ((planeOffs D v).length : ℝ) * lenG D u := by
    have hc : ((fun h : ℝ => h ^ 1) ∘ (· + lenG D u)) = fun x => x ^ 1 + lenG D u := by
      funext x; dsimp only [Function.comp_apply]; ring
    rw [hc, list_sum_map_add, list_sum_map_const]
  rw [hmap]
  simp only [pow_zero]
  rw [list_sum_map_const]; ring

lemma momG_two_append (D : BlockData) (u v : List Bool) :
    momG D 2 (u ++ v) = momG D 2 u + (lenG D u ^ 2 * momG D 0 v + 2 * lenG D u * momG D 1 v + momG D 2 v) := by
  unfold momG
  rw [planeOffs_append, List.map_append, List.sum_append, List.map_map]
  have hc : ((fun h : ℝ => h ^ 2) ∘ (· + lenG D u)) =
      fun x => x ^ 2 + (2 * lenG D u * x ^ 1 + lenG D u ^ 2) := by
    funext x; dsimp only [Function.comp_apply]; ring
  rw [hc, list_sum_map_add, list_sum_map_add, list_sum_map_mul, list_sum_map_const]
  simp only [pow_zero]
  rw [list_sum_map_const]; ring

/-- Evaluating any cubic polynomial on all plane elevations of a word `w` placed at `S`
expresses the sum in terms of `momG D 0..3 w`. -/
lemma tileG_cubic_sum (D : BlockData) (g : ℝ → ℝ) (S : ℝ) (w : List Bool) (c0 c1 c2 c3 : ℝ)
    (hg : ∀ h, 0 ≤ h → h < lenG D w → g (S + h) = c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3) :
    ((planeOffs D w).map (fun h => g (S + h))).sum =
      c0 * momG D 0 w + c1 * momG D 1 w + c2 * momG D 2 w + c3 * momG D 3 w := by
  have hcongr : (planeOffs D w).map (fun h => g (S + h)) =
      (planeOffs D w).map (fun h => c0 * h ^ 0 + (c1 * h ^ 1 + (c2 * h ^ 2 + c3 * h ^ 3))) := by
    apply List.map_congr_left
    intro h hh
    have hb := planeOffs_bounds D w h hh
    rw [hg h hb.1 hb.2]; ring
  rw [hcongr, list_sum_map_add, list_sum_map_add, list_sum_map_add,
      list_sum_map_mul, list_sum_map_mul, list_sum_map_mul, list_sum_map_mul]
  unfold momG; ring

lemma tileG_zero_sum (D : BlockData) (g : ℝ → ℝ) (S : ℝ) (w : List Bool)
    (hg : ∀ h, 0 ≤ h → h < lenG D w → g (S + h) = 0) :
    ((planeOffs D w).map (fun h => g (S + h))).sum = 0 := by
  have hcongr : (planeOffs D w).map (fun h => g (S + h)) = (planeOffs D w).map (fun _ => (0 : ℝ)) :=
    List.map_congr_left (fun h hh => hg h (planeOffs_bounds D w h hh).1 (planeOffs_bounds D w h hh).2)
  rw [hcongr, list_sum_map_const, mul_zero]

lemma subGN_length_pos (k : ℕ) (x : Bool) : 0 < (subGN k [x]).length := by
  induction k generalizing x with
  | zero => simp [subGN]
  | succ k ih =>
    rw [subGN_succ_single]
    cases x
    · simp only [sigG]
      rw [show [false, false, false, false, false, true] = [false] ++ [false, false, false, false, true] from rfl,
        subGN_append, List.length_append]
      have := ih false; omega
    · simp only [sigG]
      rw [show [false, true] = [false] ++ [true] from rfl, subGN_append, List.length_append]
      have := ih false; omega

lemma lenG_subGN_pos (D : BlockData) (k : ℕ) (x : Bool) : 0 < lenG D (subGN k [x]) :=
  lenG_pos_of_ne_nil D (List.ne_nil_of_length_pos (subGN_length_pos k x))

end

end TorquatoStillinger.Generic3D
