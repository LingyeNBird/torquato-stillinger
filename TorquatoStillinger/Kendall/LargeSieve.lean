module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section


/-!
# A discrete large sieve for separated sequences

For `y₀ < y₁ < … < y_{N-1}` with gaps `≥ δ` and total spread `≤ P/2`, and coefficients `|aᵢ| ≤ 1`,
the exponential sums `S(j) = Σᵢ aᵢ e(j yᵢ / P)` satisfy, for every block of `Q + 1` consecutive
frequencies,

  `Σ_{t ≤ Q} |S(j₀ + t)|² ≤ 8 N (Q + 1 + P/δ)`   (`large_sieve`).

Proof: Fejér's square `Σ_{u,v ≤ H} |S(b+u+v)|² = Σ_{i,i'} aᵢ āᵢ' e(bθ) G(θ)²` with
`G(θ) = Σ_{u ≤ H} e(uθ)`, `|G(θ)| ≤ 1/|sin πθ| ≤ 1/(2|θ|)`.
-/

namespace TorquatoStillinger

noncomputable section

open Finset Complex

/-- `e(t) = exp(2πit)`. -/
def ee (t : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))

lemma ee_norm (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ee_zero : ee 0 = 1 := by simp [ee]

lemma ee_conj (t : ℝ) : (starRingEnd ℂ) (ee t) = ee (-t) := by
  unfold ee
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring

lemma ee_nat_mul (n : ℕ) (t : ℝ) : ee (n * t) = ee t ^ n := by
  induction n with
  | zero => simp [ee_zero]
  | succ n ih => rw [pow_succ, ← ih, ← ee_add]; congr 1; push_cast; ring

/-- The geometric sum `G(θ) = Σ_{u ≤ H} e(uθ)`. -/
def geoS (H : ℕ) (θ : ℝ) : ℂ := ∑ u ∈ range (H + 1), ee (u * θ)

lemma norm_ee_sub_one (θ : ℝ) : ‖ee θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  unfold ee
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * θ / 2 = Real.pi * θ by ring,
    Real.norm_eq_abs, abs_mul, abs_two]

lemma geoS_bound (H : ℕ) (θ : ℝ) (hs : Real.sin (Real.pi * θ) ≠ 0) :
    ‖geoS H θ‖ ≤ 1 / |Real.sin (Real.pi * θ)| := by
  have hpos : 0 < |Real.sin (Real.pi * θ)| := abs_pos.mpr hs
  have hgeo : geoS H θ * (ee θ - 1) = ee θ ^ (H + 1) - 1 := by
    unfold geoS
    simp_rw [ee_nat_mul]
    exact geom_sum_mul _ _
  have hn : ‖geoS H θ‖ * (2 * |Real.sin (Real.pi * θ)|) ≤ 2 := by
    rw [← norm_ee_sub_one, ← norm_mul, hgeo]
    calc ‖ee θ ^ (H + 1) - 1‖ ≤ ‖ee θ ^ (H + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, ee_norm]; norm_num
  rw [le_div_iff₀ hpos]; linarith

/-- Jordan: for `|θ| ≤ 1/2`, `θ ≠ 0`, `|G(θ)|² ≤ 1/(4θ²)`. -/
lemma geoS_sq_bound (H : ℕ) {θ : ℝ} (h1 : |θ| ≤ 1 / 2) (h0 : θ ≠ 0) :
    ‖geoS H θ‖ ^ 2 ≤ 1 / (4 * θ ^ 2) := by
  have hpi := Real.pi_pos
  have ha : 0 < |θ| := abs_pos.mpr h0
  have hj : 2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
    have := Real.mul_le_sin (x := Real.pi * |θ|) (by positivity) (by nlinarith)
    rw [show 2 / Real.pi * (Real.pi * |θ|) = 2 * |θ| by field_simp] at this
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h] at this ⊢
      rw [abs_of_nonneg (by linarith)]; exact this
    · rw [abs_of_nonpos h] at this ⊢
      rw [show Real.pi * θ = -(Real.pi * -θ) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg (by linarith)]; exact this
  have hs : Real.sin (Real.pi * θ) ≠ 0 := by
    intro h; rw [h, abs_zero] at hj; linarith
  have hb := geoS_bound H θ hs
  have hb' : ‖geoS H θ‖ ≤ 1 / (2 * |θ|) := hb.trans (one_div_le_one_div_of_le (by positivity) hj)
  calc ‖geoS H θ‖ ^ 2 ≤ (1 / (2 * |θ|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb' 2
    _ = 1 / (4 * θ ^ 2) := by rw [div_pow, mul_pow, sq_abs]; norm_num

/-! ### Fejér expansion -/

/-- Exponential sum `S(j) = Σ_{i<N} aᵢ e(j yᵢ / P)`. -/
def Ssum (N : ℕ) (a : ℕ → ℂ) (y : ℕ → ℝ) (P : ℝ) (j : ℤ) : ℂ :=
  ∑ i ∈ range N, a i * ee (j * y i / P)

lemma sq_norm_eq_mul_conj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.sq_norm]

lemma sq_norm_Ssum (N : ℕ) (a : ℕ → ℂ) (y : ℕ → ℝ) (P : ℝ) (j : ℤ) :
    ((‖Ssum N a y P j‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ range N, ∑ i' ∈ range N, a i * (starRingEnd ℂ) (a i') * ee (j * ((y i - y i') / P)) := by
  rw [sq_norm_eq_mul_conj]
  unfold Ssum
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun i' _ => ?_))
  rw [map_mul, ee_conj]
  rw [show a i * ee (j * y i / P) * ((starRingEnd ℂ) (a i') * ee (-(j * y i' / P))) =
    a i * (starRingEnd ℂ) (a i') * (ee (j * y i / P) * ee (-(j * y i' / P))) by ring, ← ee_add]
  congr 2; ring

lemma geo_double (H : ℕ) (b : ℤ) (θ : ℝ) :
    ∑ u ∈ range (H + 1), ∑ v ∈ range (H + 1), ee (((b + u + v : ℤ) : ℝ) * θ) =
      ee (b * θ) * geoS H θ ^ 2 := by
  unfold geoS
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← ee_add, ← ee_add]; congr 1; push_cast; ring

lemma fejer_expand (N : ℕ) (a : ℕ → ℂ) (y : ℕ → ℝ) (P : ℝ) (b : ℤ) (H : ℕ) :
    ((∑ u ∈ range (H + 1), ∑ v ∈ range (H + 1), ‖Ssum N a y P (b + u + v)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ range N, ∑ i' ∈ range N, a i * (starRingEnd ℂ) (a i') *
        (ee (b * ((y i - y i') / P)) * geoS H ((y i - y i') / P) ^ 2) := by
  simp only [Complex.ofReal_sum, sq_norm_Ssum]
  have step : ∀ F : ℕ → ℕ → ℕ → ℕ → ℂ,
      ∑ u ∈ range (H + 1), ∑ v ∈ range (H + 1), ∑ i ∈ range N, ∑ i' ∈ range N, F u v i i' =
        ∑ i ∈ range N, ∑ i' ∈ range N, ∑ u ∈ range (H + 1), ∑ v ∈ range (H + 1), F u v i i' := by
    intro F
    calc _ = ∑ u ∈ range (H + 1), ∑ i ∈ range N, ∑ v ∈ range (H + 1), ∑ i' ∈ range N, F u v i i' :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
      _ = ∑ i ∈ range N, ∑ u ∈ range (H + 1), ∑ v ∈ range (H + 1), ∑ i' ∈ range N, F u v i i' :=
          Finset.sum_comm
      _ = ∑ i ∈ range N, ∑ u ∈ range (H + 1), ∑ i' ∈ range N, ∑ v ∈ range (H + 1), F u v i i' :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun u _ => Finset.sum_comm))
      _ = _ := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  rw [step]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun i' _ => ?_))
  rw [← geo_double, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.mul_sum]

/-! ### Counting the off-diagonal terms -/

lemma sum_inv_sq_le (n : ℕ) : ∑ k ∈ range n, 1 / ((k : ℝ) + 1) ^ 2 ≤ (2 : ℝ) - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < n + 1 := by positivity
    have key : 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 / (n + 1) - 2 / ((n + 1 : ℕ) + 1) := by
      push_cast
      rw [div_sub_div _ _ h1.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at ih key ⊢
    linarith

lemma off_diag_le (N i : ℕ) (hi : i < N) :
    ∑ i' ∈ range N, (if i' = i then 0 else 1 / ((i : ℝ) - i') ^ 2) ≤ 4 := by
  obtain ⟨r, rfl⟩ : ∃ r, N = (i + 1) + r := ⟨N - (i + 1), by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ, if_pos rfl, add_zero]
  have hL : ∑ x ∈ range i, (if x = i then 0 else 1 / ((i : ℝ) - x) ^ 2) =
      ∑ k ∈ range i, 1 / ((k : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    rw [if_neg (by omega)]
    congr 2
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hR : ∑ x ∈ range r, (if i + 1 + x = i then 0 else 1 / ((i : ℝ) - ↑(i + 1 + x)) ^ 2) =
      ∑ k ∈ range r, 1 / ((k : ℝ) + 1) ^ 2 := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [if_neg (by omega)]
    congr 1; push_cast; ring
  rw [hL, hR]
  have := sum_inv_sq_le i
  have := sum_inv_sq_le r
  have : (0 : ℝ) ≤ 2 / ((i : ℝ) + 1) := by positivity
  have : (0 : ℝ) ≤ 2 / ((r : ℝ) + 1) := by positivity
  linarith

/-! ### The large sieve -/

lemma sep_of_gaps {y : ℕ → ℝ} {δ : ℝ} (hgap : ∀ i, y i + δ ≤ y (i + 1)) {i i' : ℕ} (h : i ≤ i') :
    ((i' : ℝ) - i) * δ ≤ y i' - y i := by
  induction h with
  | refl => simp
  | @step m _ ih => have := hgap m; push_cast; linarith

lemma sep_abs {y : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hgap : ∀ i, y i + δ ≤ y (i + 1)) (i i' : ℕ) :
    |(i : ℝ) - i'| * δ ≤ |y i - y i'| := by
  rcases le_total i i' with h | h
  · have h1 := sep_of_gaps hgap h
    have h2 : (i : ℝ) ≤ i' := by exact_mod_cast h
    rw [abs_sub_comm (i : ℝ), abs_of_nonneg (sub_nonneg.mpr h2)]
    exact h1.trans ((le_abs_self _).trans (abs_sub_comm _ _).le)
  · have h1 := sep_of_gaps hgap h
    have h2 : (i' : ℝ) ≤ i := by exact_mod_cast h
    rw [abs_of_nonneg (sub_nonneg.mpr h2)]
    exact h1.trans (le_abs_self _)

/-- Sum of `|G(θ_{ii'})|²` over all pairs. -/
lemma pair_sum_bound (N H : ℕ) (y : ℕ → ℝ) {P δ : ℝ} (hP : 0 < P) (hδ : 0 < δ)
    (hgap : ∀ i, y i + δ ≤ y (i + 1)) (hspan : ∀ i < N, ∀ i' < N, |y i - y i'| ≤ P / 2) :
    ∑ i ∈ range N, ∑ i' ∈ range N, ‖geoS H ((y i - y i') / P)‖ ^ 2 ≤
      N * ((H + 1) ^ 2 + P ^ 2 / δ ^ 2) := by
  have hrow : ∀ i ∈ range N, ∑ i' ∈ range N, ‖geoS H ((y i - y i') / P)‖ ^ 2 ≤
      (H + 1) ^ 2 + P ^ 2 / δ ^ 2 := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hterm : ∀ i' ∈ range N, ‖geoS H ((y i - y i') / P)‖ ^ 2 ≤
        (if i' = i then ((H : ℝ) + 1) ^ 2 else 0) +
          P ^ 2 / (4 * δ ^ 2) * (if i' = i then 0 else 1 / ((i : ℝ) - i') ^ 2) := by
      intro i' hi''
      by_cases h : i' = i
      · subst h
        simp only [sub_self, zero_div, if_true, mul_zero, add_zero]
        unfold geoS
        simp only [mul_zero, ee_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [norm_natCast]; push_cast; rfl
      · simp only [if_neg h, zero_add]
        have hsep := sep_abs hδ.le hgap i i'
        have hne : (i : ℝ) ≠ i' := by exact_mod_cast (Ne.symm h)
        have hd : 0 < |(i : ℝ) - i'| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have hθ0 : (y i - y i') / P ≠ 0 := by
          apply div_ne_zero _ hP.ne'
          intro h0; rw [h0, abs_zero] at hsep; nlinarith
        have hθ1 : |(y i - y i') / P| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]
          have := hspan i hi' i' (Finset.mem_range.mp hi''); linarith
        refine (geoS_sq_bound H hθ1 hθ0).trans ?_
        rw [div_pow, ← sq_abs (y i - y i')]
        have hy2 : (|(i : ℝ) - i'| * δ) ^ 2 ≤ |y i - y i'| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsep 2
        rw [← sq_abs ((i : ℝ) - i')]
        rw [show 1 / (4 * (|y i - y i'| ^ 2 / P ^ 2)) = P ^ 2 / (4 * |y i - y i'| ^ 2) by
          field_simp]
        rw [show P ^ 2 / (4 * δ ^ 2) * (1 / |(i : ℝ) - i'| ^ 2) = P ^ 2 / (4 * (|(i : ℝ) - i'| * δ) ^ 2) by
          field_simp]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' (range N) i, if_pos hi]
    have := off_diag_le N i hi'
    have : P ^ 2 / (4 * δ ^ 2) * ∑ i' ∈ range N, (if i' = i then 0 else 1 / ((i : ℝ) - i') ^ 2) ≤
        P ^ 2 / (4 * δ ^ 2) * 4 := mul_le_mul_of_nonneg_left this (by positivity)
    have e : P ^ 2 / (4 * δ ^ 2) * 4 = P ^ 2 / δ ^ 2 := by field_simp
    linarith
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Large sieve** for a separated, sorted sequence. -/
theorem large_sieve (N : ℕ) (a : ℕ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (y : ℕ → ℝ) {P δ : ℝ} (hP : 0 < P)
    (hδ : 0 < δ) (hgap : ∀ i, y i + δ ≤ y (i + 1)) (hspan : ∀ i < N, ∀ i' < N, |y i - y i'| ≤ P / 2)
    (j0 : ℤ) (Q : ℕ) :
    ∑ t ∈ range (Q + 1), ‖Ssum N a y P (j0 + t)‖ ^ 2 ≤ 8 * N * (Q + 1 + P / δ) := by
  set H := 2 * Q + ⌈P / δ⌉₊ with hH
  set b : ℤ := j0 - ((H - Q : ℕ) : ℤ) with hb
  -- (A) the Fejér square
  have hA : ∑ u ∈ range (H + 1), ∑ v ∈ range (H + 1), ‖Ssum N a y P (b + u + v)‖ ^ 2 ≤
      N * ((H + 1) ^ 2 + P ^ 2 / δ ^ 2) := by
    have h0 : 0 ≤ ∑ u ∈ range (H + 1), ∑ v ∈ range (H + 1), ‖Ssum N a y P (b + u + v)‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
    have hn := congrArg norm (fejer_expand N a y P b H)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at hn
    rw [hn]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _)) ?_
    refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun i' _ => ?_)))
      (pair_sum_bound N H y hP hδ hgap hspan)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, ee_norm, Complex.norm_conj]
    have h1 := ha i; have h2 := ha i'
    have : ‖a i‖ * ‖a i'‖ ≤ 1 := by
      have := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one; linarith
    have hg : 0 ≤ ‖geoS H ((y i - y i') / P)‖ ^ 2 := by positivity
    nlinarith
  -- (B) multiplicity
  have hB : ((H - Q + 1 : ℕ) : ℝ) * ∑ t ∈ range (Q + 1), ‖Ssum N a y P (j0 + t)‖ ^ 2 ≤
      ∑ u ∈ range (H + 1), ∑ v ∈ range (H + 1), ‖Ssum N a y P (b + u + v)‖ ^ 2 := by
    set F : ℕ × ℕ → ℝ := fun p => ‖Ssum N a y P (b + p.1 + p.2)‖ ^ 2 with hF
    have e1 : ∑ u ∈ range (H + 1), ∑ v ∈ range (H + 1), ‖Ssum N a y P (b + u + v)‖ ^ 2 =
        ∑ p ∈ range (H + 1) ×ˢ range (H + 1), F p := by rw [Finset.sum_product]
    set φ : ℕ × ℕ → ℕ × ℕ := fun q => (H - Q + q.1 - q.2, q.2) with hφ
    have hinj : Set.InjOn φ ↑(range (Q + 1) ×ˢ range (H - Q + 1)) := by
      intro q hq q' hq' h
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hq hq'
      simp only [hφ, Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2
    have hsub : (range (Q + 1) ×ˢ range (H - Q + 1)).image φ ⊆ range (H + 1) ×ˢ range (H + 1) := by
      intro p hp
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at hp ⊢
      obtain ⟨q, ⟨h1, h2⟩, rfl⟩ := hp
      simp only [hφ]; omega
    have e2 : ∑ q ∈ range (Q + 1) ×ˢ range (H - Q + 1), F (φ q) =
        ((H - Q + 1 : ℕ) : ℝ) * ∑ t ∈ range (Q + 1), ‖Ssum N a y P (j0 + t)‖ ^ 2 := by
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have : ∀ v ∈ range (H - Q + 1), F (φ (t, v)) = ‖Ssum N a y P (j0 + t)‖ ^ 2 := by
        intro v hv
        have ht' := Finset.mem_range.mp ht; have hv' := Finset.mem_range.mp hv
        simp only [hF, hφ]
        congr 3
        rw [hb]; push_cast [Nat.cast_sub (show Q ≤ H by omega),
          Nat.cast_sub (show v ≤ H - Q + t by omega)]
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← e2, e1, ← Finset.sum_image (f := F) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by simp only [hF]; positivity)
  -- (C) algebra
  have hceil : P / δ ≤ ⌈P / δ⌉₊ := Nat.le_ceil _
  have hceil2 : (⌈P / δ⌉₊ : ℝ) < P / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hHr : (H : ℝ) = 2 * Q + ⌈P / δ⌉₊ := by rw [hH]; push_cast; ring
  have hm : ((H - Q + 1 : ℕ) : ℝ) = H - Q + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [hm] at hB
  have hPd : P ^ 2 / δ ^ 2 ≤ ((H : ℝ) + 1) ^ 2 := by
    rw [← div_pow]
    have : P / δ ≤ (H : ℝ) + 1 := by rw [hHr]; linarith [Nat.cast_nonneg (α := ℝ) Q]
    exact pow_le_pow_left₀ (by positivity) this 2
  set T := ∑ t ∈ range (Q + 1), ‖Ssum N a y P (j0 + t)‖ ^ 2
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun _ _ => by positivity)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hmain : ((H : ℝ) - Q + 1) * T ≤ N * (2 * ((H : ℝ) + 1) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hPd hN0
    nlinarith
  have hpos : ((H : ℝ) + 1) / 2 ≤ (H : ℝ) - Q + 1 := by rw [hHr]; linarith [Nat.cast_nonneg (α := ℝ) ⌈P / δ⌉₊]
  have hH1 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  have hT : T ≤ 4 * N * ((H : ℝ) + 1) := by
    have h1 : ((H : ℝ) + 1) / 2 * T ≤ N * (2 * ((H : ℝ) + 1) ^ 2) :=
      le_trans (mul_le_mul_of_nonneg_right hpos hT0) hmain
    have h2 : ((H : ℝ) + 1) * (T - 4 * N * ((H : ℝ) + 1)) ≤ 0 := by nlinarith
    nlinarith
  calc T ≤ 4 * N * ((H : ℝ) + 1) := hT
    _ ≤ 8 * N * (Q + 1 + P / δ) := by
        rw [hHr]
        have : (2 * (Q : ℝ) + ⌈P / δ⌉₊ + 1) ≤ 2 * (Q + 1 + P / δ) := by
          have : 0 ≤ P / δ := by positivity
          linarith
        nlinarith

end

end TorquatoStillinger
