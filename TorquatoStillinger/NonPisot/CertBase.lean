module

public import TorquatoStillinger.NonPisot.Supertile

@[expose] public section


/-!
# Generic lemmas for the finite certificates (rational enclosures and per-letter steps)
-/

namespace TorquatoStillinger

noncomputable section

lemma prod_bounds {a b al ah bl bh : ℝ} (ha : al ≤ a ∧ a ≤ ah) (hb : bl ≤ b ∧ b ≤ bh)
    (hal : 0 ≤ al) (hbl : 0 ≤ bl) : al * bl ≤ a * b ∧ a * b ≤ ah * bh :=
  ⟨mul_le_mul ha.1 hb.1 hbl (le_trans hal ha.1),
   mul_le_mul ha.2 hb.2 (le_trans hbl hb.1) (le_trans hal (le_trans ha.1 ha.2))⟩

lemma div_bounds {a b al ah bl bh : ℝ} (ha : al ≤ a ∧ a ≤ ah) (hb : bl ≤ b ∧ b ≤ bh)
    (hal : 0 ≤ al) (hbl : 0 < bl) : al / bh ≤ a / b ∧ a / b ≤ ah / bl := by
  have hb0 : 0 < b := lt_of_lt_of_le hbl hb.1
  constructor
  · exact div_le_div₀ (le_trans hal ha.1) ha.1 hb0 hb.2
  · exact div_le_div₀ (le_trans hal (le_trans ha.1 ha.2)) ha.2 hbl hb.1

lemma s2_b : (14142135623 : ℝ) / 10 ^ 10 ≤ s2 ∧ s2 ≤ 14142135624 / 10 ^ 10 :=
  ⟨le_of_lt s2_tight.1, le_of_lt s2_tight.2⟩
lemma s17_b : (41231056256 : ℝ) / 10 ^ 10 ≤ s17 ∧ s17 ≤ 41231056257 / 10 ^ 10 :=
  ⟨le_of_lt s17_tight.1, le_of_lt s17_tight.2⟩
lemma tt_b : (6546536707 : ℝ) / 10 ^ 10 ≤ tt ∧ tt ≤ 6546536708 / 10 ^ 10 :=
  ⟨le_of_lt tt_tight.1, le_of_lt tt_tight.2⟩

lemma negl2_b : (15615528128 : ℝ) / 10 ^ 10 ≤ -lam2 ∧ -lam2 ≤ 156155281285 / 10 ^ 11 := by
  unfold lam2; constructor <;> linarith [s17_b.1, s17_b.2]

lemma lam1_b : (25615528128 : ℝ) / 10 ^ 10 ≤ lam1 ∧ lam1 ≤ 256155281285 / 10 ^ 11 := by
  unfold lam1; constructor <;> linarith [s17_b.1, s17_b.2]

lemma s7p_b : (98284271246 : ℝ) / 10 ^ 10 ≤ 7 + 2 * s2 ∧ 7 + 2 * s2 ≤ 98284271248 / 10 ^ 10 := by
  constructor <;> linarith [s2_b.1, s2_b.2]

lemma s4p_b : (68284271246 : ℝ) / 10 ^ 10 ≤ 4 + 2 * s2 ∧ 4 + 2 * s2 ≤ 68284271248 / 10 ^ 10 := by
  constructor <;> linarith [s2_b.1, s2_b.2]

lemma den_b : (22176035146 : ℝ) / 10 ^ 9 ≤ den ∧ den ≤ 22176035148 / 10 ^ 9 := by
  have h := prod_bounds negl2_b s7p_b (by norm_num) (by norm_num)
  have hd : den = (4 + 2 * s2) + (-lam2) * (7 + 2 * s2) := by unfold den; ring
  rw [hd]; constructor <;> nlinarith [s4p_b.1, s4p_b.2, h.1, h.2]

lemma coefA_eq : coefA = tt * den / s17 := by
  unfold coefA; rw [hA_sub_lam2_hB, lam1_sub_lam2]

lemma coefA_b : (3521040722 : ℝ) / 10 ^ 9 ≤ coefA ∧ coefA ≤ 3521040724 / 10 ^ 9 := by
  rw [coefA_eq]
  have h1 := prod_bounds tt_b den_b (by norm_num) (by norm_num)
  have h2 := div_bounds h1 s17_b (by norm_num) (by norm_num)
  constructor
  · refine le_trans ?_ h2.1; norm_num
  · refine le_trans h2.2 ?_; norm_num

lemma pLen_true_b : (3521040722 : ℝ) / 10 ^ 9 ≤ pLen true ∧ pLen true ≤ 3521040724 / 10 ^ 9 := by
  simp only [pLen, ite_true]; exact coefA_b

lemma pLen_false_b : (9019331765 : ℝ) / 10 ^ 9 ≤ pLen false ∧ pLen false ≤ 9019331771 / 10 ^ 9 := by
  simp only [pLen, Bool.false_eq_true, ite_false]
  have h := prod_bounds coefA_b lam1_b (by norm_num) (by norm_num)
  constructor
  · refine le_trans ?_ h.1; norm_num
  · refine le_trans h.2 ?_; norm_num

lemma coefB_eq : coefB = tt * (lam1 * (7 + 2 * s2) - (4 + 2 * s2)) / s17 := by
  unfold coefB; rw [lam1_sub_lam2, hA_tt, hB_tt]; ring

lemma coefB_b : 0 ≤ coefB ∧ coefB ≤ 3 := by
  rw [coefB_eq]
  have hn := prod_bounds lam1_b s7p_b (by norm_num) (by norm_num)
  have hnum : (1834 : ℝ) / 100 ≤ lam1 * (7 + 2 * s2) - (4 + 2 * s2) ∧
      lam1 * (7 + 2 * s2) - (4 + 2 * s2) ≤ 1836 / 100 := by
    constructor <;> nlinarith [s4p_b.1, s4p_b.2, hn.1, hn.2]
  have h1 := prod_bounds tt_b hnum (by norm_num) (by norm_num)
  have h2 := div_bounds h1 s17_b (by norm_num) (by norm_num)
  constructor
  · exact le_trans (by norm_num) h2.1
  · exact le_trans h2.2 (by norm_num)

lemma qLen_true_abs : |qLen true| ≤ 3 := by
  simp only [qLen, ite_true]; rw [abs_le]; constructor <;> linarith [coefB_b.1, coefB_b.2]

lemma qLen_false_abs : |qLen false| ≤ 5 := by
  simp only [qLen, Bool.false_eq_true, ite_false]
  have h := prod_bounds coefB_b negl2_b (le_refl 0) (by norm_num)
  rw [abs_le]; constructor <;> nlinarith [h.1, h.2]

lemma psi_true_b : (224141182 : ℝ) / 10 ^ 9 ≤ psi true ∧ psi true ≤ 224141183 / 10 ^ 9 := by
  rw [psi_true_eq]
  have hn : (12 : ℝ) * (14142135623 / 10 ^ 10 - 1) ≤ 12 * (s2 - 1) ∧
      12 * (s2 - 1) ≤ 12 * (14142135624 / 10 ^ 10 - 1) := by
    constructor <;> linarith [s2_b.1, s2_b.2]
  have h := div_bounds hn den_b (by norm_num) (by norm_num)
  constructor
  · refine le_trans ?_ h.1; norm_num
  · refine le_trans h.2 ?_; norm_num

lemma psi_false_b : (-350008296 : ℝ) / 10 ^ 9 ≤ psi false ∧ psi false ≤ -350008293 / 10 ^ 9 := by
  rw [psi_false_eq]
  have h := prod_bounds negl2_b psi_true_b (by norm_num) (by norm_num)
  have e : lam2 * psi true = -((-lam2) * psi true) := by ring
  rw [e]
  constructor
  · have : (-lam2) * psi true ≤ 350008296 / 10 ^ 9 := le_trans h.2 (by norm_num)
    linarith
  · have : (350008293 : ℝ) / 10 ^ 9 ≤ (-lam2) * psi true := le_trans (by norm_num) h.1
    linarith

/-- `K̃ = P / (|λ₂| - 1)`. -/
def Ktilde : ℝ := Pconst / (-lam2 - 1)

lemma Ktilde_le : Ktilde ≤ 623286516 / 10 ^ 9 := by
  unfold Ktilde Pconst
  have hP : (350008293 : ℝ) / 10 ^ 9 ≤ -psi false ∧ -psi false ≤ 350008296 / 10 ^ 9 := by
    constructor <;> linarith [psi_false_b.1, psi_false_b.2]
  have hd : (5615528128 : ℝ) / 10 ^ 10 ≤ -lam2 - 1 ∧ -lam2 - 1 ≤ 56155281285 / 10 ^ 11 := by
    constructor <;> linarith [negl2_b.1, negl2_b.2]
  have h := div_bounds hP hd (by norm_num) (by norm_num)
  exact le_trans h.2 (by norm_num)

lemma Ktilde_nonneg : 0 ≤ Ktilde := by
  unfold Ktilde Pconst
  apply div_nonneg <;> linarith [psi_false_b.2, negl2_b.1]

/-! ### `chordLen 60` bounds -/

lemma chordLen60 (u : ℝ) : chordLen 60 u = (2 / L) * Real.sqrt (max (3600 - u ^ 2) 0) := by
  unfold chordLen; norm_num

lemma two_div_L_pos : 0 < 2 / L := div_pos (by norm_num) L_pos

lemma sqrt_lower (u lo hi s : ℝ) (hlo : lo ≤ u) (hhi : u ≤ hi) (_hs : 0 ≤ s)
    (h1 : s ^ 2 + lo ^ 2 ≤ 3600) (h2 : s ^ 2 + hi ^ 2 ≤ 3600) : (2 / L) * s ≤ chordLen 60 u := by
  rw [chordLen60]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt two_div_L_pos)
  have hu : u ^ 2 ≤ max (lo ^ 2) (hi ^ 2) := by
    rcases le_total 0 u with h | h
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have hs2 : s ^ 2 ≤ max (3600 - u ^ 2) 0 := by
    refine le_trans ?_ (le_max_left _ _)
    rcases le_total (lo ^ 2) (hi ^ 2) with h | h
    · rw [max_eq_right h] at hu; linarith
    · rw [max_eq_left h] at hu; linarith
  exact Real.le_sqrt_of_sq_le hs2 |>.trans' le_rfl

lemma sqrt_upper (u m S : ℝ) (hm : m ≤ u ^ 2) (hS : 0 ≤ S) (h : 3600 - m ≤ S ^ 2) :
    chordLen 60 u ≤ (2 / L) * S := by
  rw [chordLen60]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt two_div_L_pos)
  rw [show S = Real.sqrt (S ^ 2) from (Real.sqrt_sq hS).symm]
  apply Real.sqrt_le_sqrt
  apply max_le (by linarith) (sq_nonneg S)

/-! ### Per-letter position bounds and steps -/

lemma u_bounds (x : Bool) (P Q ε δ y0 Plo Phi Qb ε0 η plo phi qb : ℝ)
    (hP1 : Plo ≤ P) (hP2 : P ≤ Phi) (hQ : |Q| ≤ Qb) (hε : |ε| ≤ ε0) (hδ : |δ| ≤ η)
    (hp : plo ≤ pLen x ∧ pLen x ≤ phi) (hq : |qLen x| ≤ qb) (hε0 : 0 ≤ ε0) :
    Plo + plo - ε0 * (Qb + qb) - y0 - η ≤ P + pLen x + ε * (Q + qLen x) - y0 - δ ∧
      P + pLen x + ε * (Q + qLen x) - y0 - δ ≤ Phi + phi + ε0 * (Qb + qb) - y0 + η := by
  have h1 : |ε * (Q + qLen x)| ≤ ε0 * (Qb + qb) := by
    rw [abs_mul]
    exact mul_le_mul hε (le_trans (abs_add_le _ _) (add_le_add hQ hq)) (abs_nonneg _) hε0
  have h2 := abs_le.mp h1
  have h3 := abs_le.mp hδ
  constructor <;> linarith [hp.1, hp.2]

lemma MTn_nil (r y0 P Q ε δ : ℝ) : MTn r y0 [] P Q ε δ = 0 := rfl

lemma step_ge (x : Bool) (w : List Bool) (P Q ε δ y0 A B : ℝ)
    (h1 : A ≤ psi x * chordLen 60 (P + pLen x + ε * (Q + qLen x) - y0 - δ))
    (h2 : B ≤ MTn 60 y0 w (P + pLen x) (Q + qLen x) ε δ) :
    A + B ≤ MTn 60 y0 (x :: w) P Q ε δ := by
  simp only [MTn]; linarith

lemma step_le (x : Bool) (w : List Bool) (P Q ε δ y0 A B : ℝ)
    (h1 : psi x * chordLen 60 (P + pLen x + ε * (Q + qLen x) - y0 - δ) ≤ A)
    (h2 : MTn 60 y0 w (P + pLen x) (Q + qLen x) ε δ ≤ B) :
    MTn 60 y0 (x :: w) P Q ε δ ≤ A + B := by
  simp only [MTn]; linarith

/-- Lower bound for a `b`-term (`ψ_b > 0`). -/
lemma termB_ge (u lo hi s : ℝ) (hlo : lo ≤ u) (hhi : u ≤ hi) (hs : 0 ≤ s)
    (h1 : s ^ 2 + lo ^ 2 ≤ 3600) (h2 : s ^ 2 + hi ^ 2 ≤ 3600) :
    (224141182 / 10 ^ 9) * ((2 / L) * s) ≤ psi true * chordLen 60 u := by
  have hc := sqrt_lower u lo hi s hlo hhi hs h1 h2
  have hp := psi_true_b
  have h0 : 0 ≤ (2 / L) * s := mul_nonneg (le_of_lt two_div_L_pos) hs
  exact mul_le_mul hp.1 hc h0 (by linarith)

lemma termB_ge0 (u : ℝ) : (224141182 / 10 ^ 9) * ((2 / L) * 0) ≤ psi true * chordLen 60 u := by
  simp only [mul_zero]; exact mul_nonneg (by linarith [psi_true_b.1]) (chordLen_nonneg _ _)

/-- Lower bound for an `a`-term (`ψ_a < 0`). -/
lemma termA_ge (u m S : ℝ) (hm : m ≤ u ^ 2) (hS : 0 ≤ S) (h : 3600 - m ≤ S ^ 2) :
    (-350008296 / 10 ^ 9) * ((2 / L) * S) ≤ psi false * chordLen 60 u := by
  have hc := sqrt_upper u m S hm hS h
  have hp := psi_false_b
  have hc0 := chordLen_nonneg 60 u
  nlinarith

/-- Upper bound for a `b`-term. -/
lemma termB_le (u m S : ℝ) (hm : m ≤ u ^ 2) (hS : 0 ≤ S) (h : 3600 - m ≤ S ^ 2) :
    psi true * chordLen 60 u ≤ (224141183 / 10 ^ 9) * ((2 / L) * S) := by
  have hc := sqrt_upper u m S hm hS h
  have hp := psi_true_b
  have hc0 := chordLen_nonneg 60 u
  nlinarith

/-- Upper bound for an `a`-term. -/
lemma termA_le (u lo hi s : ℝ) (hlo : lo ≤ u) (hhi : u ≤ hi) (hs : 0 ≤ s)
    (h1 : s ^ 2 + lo ^ 2 ≤ 3600) (h2 : s ^ 2 + hi ^ 2 ≤ 3600) :
    psi false * chordLen 60 u ≤ (-350008293 / 10 ^ 9) * ((2 / L) * s) := by
  have hc := sqrt_lower u lo hi s hlo hhi hs h1 h2
  have hp := psi_false_b
  have h0 : 0 ≤ (2 / L) * s := mul_nonneg (le_of_lt two_div_L_pos) hs
  nlinarith

lemma termA_le0 (u : ℝ) : psi false * chordLen 60 u ≤ (-350008293 / 10 ^ 9) * ((2 / L) * 0) := by
  simp only [mul_zero]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [psi_false_b.2]) (chordLen_nonneg _ _)

end

end TorquatoStillinger
