module

public import TorquatoStillinger.Laminate3D.Planes
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section


/-!
# The 3D layered point set and its ball counts

Points are `(Y3 n, p)` with `n ∈ ℤ` (plane heights from the fixed point of `a ↦ aaaaab, b ↦ ab`)
and `p ∈ P₂ = Sigma7Packing omegaPer` (every plane is the same periodic Σ7 laminate).
Coordinates are `(height, in-plane)`. On a box, the ball count is a finite sum of indicators of
closed sets (`ballCount3_eq_sum`), and it splits into the disk counts of the planes
(`ballCount3_eq_planes`).
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Finset

abbrev Vec3 := ℝ × Vec2

def dist3Sq (w z : Vec3) : ℝ := (w.1 - z.1) ^ 2 + distSq w.2 z.2

/-- The 3D laminate. -/
def lam3D : Set Vec3 := Set.range (fun p : ℤ × Site omP => (Y3 p.1, sitePos omP p.2))

def ballCount3 (X : Set Vec3) (z : Vec3) (R : ℝ) : ℕ := (X ∩ {w | dist3Sq w z ≤ R ^ 2}).ncard

def box3 (M : ℝ) : Set Vec3 := Set.Icc (-M) M ×ˢ sqBox M

def boxVar3 (X : Set Vec3) (M R μ : ℝ) : ℝ :=
  1 / (2 * M) ^ 3 * ∫ z in box3 M, ((ballCount3 X z R : ℝ) - μ) ^ 2

/-- Deterministic hyperuniformity in three dimensions (window volume `∝ R³`). -/
def IsHyperuniform3 (X : Set Vec3) : Prop :=
  ∃ μ : ℝ → ℝ, ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M₀ : ℝ, ∃ M ≥ M₀, boxVar3 X M R (μ R) ≤ ε * R ^ 3

lemma distSq_nonneg' (u v : Vec2) : 0 ≤ distSq u v := distSq_nonneg u v

lemma lam3D_map_injective : Function.Injective (fun p : ℤ × Site omP => (Y3 p.1, sitePos omP p.2)) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Y3_strictMono.injective h.1) (sitePos_injective omP h.2)

/-- Planes near height `y` have bounded index. -/
lemma index_bound {n : ℤ} {y R M : ℝ} (hy : |y| ≤ M) (h : (Y3 n - y) ^ 2 ≤ R ^ 2) (hR : 0 ≤ R) :
    (|n| : ℝ) ≤ M + R := by
  have h1 : |Y3 n - y| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]; exact Real.sqrt_le_sqrt h
  have h2 := abs_Y3_ge n
  have h3 : |Y3 n| ≤ |Y3 n - y| + |y| := by
    have := abs_add_le (Y3 n - y) y; simpa using this
  linarith

/-- **Ball count as a finite sum of indicators.** -/
theorem ballCount3_eq_sum_of (M R : ℝ) (hR : 0 ≤ R) (B2 : ℕ)
    (hB2 : ∀ x : Vec2, |x.1| ≤ M → |x.2| ≤ M → ∀ i : Site omP, distSq (sitePos omP i) x ≤ R ^ 2 →
      -(B2 : ℤ) ≤ i.blk ∧ i.blk < (B2 : ℤ) ∧ -(B2 : ℤ) ≤ i.horz ∧ i.horz < (B2 : ℤ))
    (B : ℕ) (hB : M + R ≤ B) (z : Vec3) (hz : z ∈ box3 M) :
      (ballCount3 lam3D z R : ℝ) =
        ∑ n ∈ Finset.Icc (-(B : ℤ)) B, ∑ i ∈ siteBox omP B2,
          if dist3Sq (Y3 n, sitePos omP i) z ≤ R ^ 2 then (1 : ℝ) else 0 := by
  classical
  obtain ⟨⟨hy1, hy2⟩, ⟨⟨hu1, hu2⟩, ⟨hu3, hu4⟩⟩⟩ := hz
  set T := (Finset.Icc (-(B : ℤ)) B ×ˢ siteBox omP B2).filter
    (fun p : ℤ × Site omP => dist3Sq (Y3 p.1, sitePos omP p.2) z ≤ R ^ 2)
  have hset : lam3D ∩ {w | dist3Sq w z ≤ R ^ 2} =
      (fun p : ℤ × Site omP => (Y3 p.1, sitePos omP p.2)) '' (T : Set (ℤ × Site omP)) := by
    ext w
    simp only [lam3D, Set.mem_inter_iff, Set.mem_range, Set.mem_setOf_eq, Set.mem_image,
      Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, mem_siteBox, T]
    constructor
    · rintro ⟨⟨p, rfl⟩, hd⟩
      refine ⟨p, ⟨⟨?_, ?_⟩, hd⟩, rfl⟩
      · have h1 : (Y3 p.1 - z.1) ^ 2 ≤ R ^ 2 := by
          have := distSq_nonneg' (sitePos omP p.2) z.2; unfold dist3Sq at hd; simp only at hd; linarith
        have := index_bound (abs_le.mpr ⟨hy1, hy2⟩) h1 hR
        have hB' : (|p.1| : ℝ) ≤ B := le_trans this hB
        have : |p.1| ≤ (B : ℤ) := by exact_mod_cast hB'
        constructor <;> linarith [abs_le.mp this]
      · have h2 : distSq (sitePos omP p.2) z.2 ≤ R ^ 2 := by
          have := sq_nonneg (Y3 p.1 - z.1); unfold dist3Sq at hd; simp only at hd; linarith
        exact hB2 z.2 (abs_le.mpr ⟨hu1, hu2⟩) (abs_le.mpr ⟨hu3, hu4⟩) p.2 h2
    · rintro ⟨p, ⟨_, hd⟩, rfl⟩
      exact ⟨⟨p, rfl⟩, hd⟩
  unfold ballCount3
  rw [hset, Set.ncard_image_of_injective _ lam3D_map_injective, Set.ncard_coe_finset]
  simp only [T]
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  push_cast
  rfl

theorem ballCount3_eq_sum (M R : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ B2 : ℕ, ∀ B : ℕ, M + R ≤ B → ∀ z ∈ box3 M,
      (ballCount3 lam3D z R : ℝ) =
        ∑ n ∈ Finset.Icc (-(B : ℤ)) B, ∑ i ∈ siteBox omP B2,
          if dist3Sq (Y3 n, sitePos omP i) z ≤ R ^ 2 then (1 : ℝ) else 0 := by
  obtain ⟨B2, hB2, _⟩ := uniform_box_bound omP M R hM hR
  exact ⟨B2, fun B hB z hz => ballCount3_eq_sum_of M R hR B2 hB2 B hB z hz⟩

/-! ### Integrability -/

lemma measurable_ind3 (p : Vec3) (R : ℝ) :
    Measurable (fun z : Vec3 => if dist3Sq p z ≤ R ^ 2 then (1 : ℝ) else 0) := by
  have hc : Continuous (fun z : Vec3 => dist3Sq p z) := by
    unfold dist3Sq distSq normSq dot vsub; fun_prop
  exact Measurable.ite (isClosed_le hc continuous_const).measurableSet measurable_const measurable_const

/-- `(ballCount3 - c)²` is integrable on the box. -/
theorem integrableOn_ballCount3 (M R c : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    IntegrableOn (fun z => ((ballCount3 lam3D z R : ℝ) - c) ^ 2) (box3 M) := by
  obtain ⟨B2, hB2⟩ := ballCount3_eq_sum M R hM hR
  set B := ⌈M + R⌉₊
  have hB : M + R ≤ B := Nat.le_ceil _
  set g : Vec3 → ℝ := fun z => ((∑ n ∈ Finset.Icc (-(B : ℤ)) B, ∑ i ∈ siteBox omP B2,
    if dist3Sq (Y3 n, sitePos omP i) z ≤ R ^ 2 then (1 : ℝ) else 0) - c) ^ 2
  have hgm : Measurable g := by
    have : Measurable (fun z : Vec3 => ∑ n ∈ Finset.Icc (-(B : ℤ)) B, ∑ i ∈ siteBox omP B2,
        if dist3Sq (Y3 n, sitePos omP i) z ≤ R ^ 2 then (1 : ℝ) else 0) :=
      Finset.measurable_sum _ (fun n _ => Finset.measurable_sum _ (fun i _ => measurable_ind3 _ R))
    exact (this.sub measurable_const).pow_const 2
  set Nm : ℝ := ((Finset.Icc (-(B : ℤ)) B).card : ℝ) * (siteBox omP B2).card
  have hgb : ∀ z, ‖g z‖ ≤ (Nm + |c|) ^ 2 := by
    intro z
    have h0 : 0 ≤ ∑ n ∈ Finset.Icc (-(B : ℤ)) B, ∑ i ∈ siteBox omP B2,
        (if dist3Sq (Y3 n, sitePos omP i) z ≤ R ^ 2 then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num))
    have h1 : ∑ n ∈ Finset.Icc (-(B : ℤ)) B, ∑ i ∈ siteBox omP B2,
        (if dist3Sq (Y3 n, sitePos omP i) z ≤ R ^ 2 then (1 : ℝ) else 0) ≤ Nm := by
      calc _ ≤ ∑ n ∈ Finset.Icc (-(B : ℤ)) B, ∑ i ∈ siteBox omP B2, (1 : ℝ) :=
            Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun i _ => by split_ifs <;> norm_num))
        _ = Nm := by simp [Nm]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := abs_sub (∑ n ∈ Finset.Icc (-(B : ℤ)) B, ∑ i ∈ siteBox omP B2,
        (if dist3Sq (Y3 n, sitePos omP i) z ≤ R ^ 2 then (1 : ℝ) else 0)) c
    rw [abs_of_nonneg h0] at this
    have habs : |(∑ n ∈ Finset.Icc (-(B : ℤ)) B, ∑ i ∈ siteBox omP B2,
        (if dist3Sq (Y3 n, sitePos omP i) z ≤ R ^ 2 then (1 : ℝ) else 0)) - c| ≤ Nm + |c| := by linarith
    have := (abs_le.mp habs)
    nlinarith
  have hmeas : MeasurableSet (box3 M) :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hfin : volume (box3 M) < ⊤ := by
    unfold box3 sqBox
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    simp only [Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hgi : IntegrableOn g (box3 M) :=
    IntegrableOn.of_bound hfin hgm.aestronglyMeasurable ((Nm + |c|) ^ 2) (ae_of_all _ hgb)
  exact hgi.congr_fun (fun z hz => by simp only [g, hB2 B hB z hz]) hmeas

/-! ### Splitting into planes -/

/-- In-plane disk count as a filtered card, for any site box that captures all sites within `R`. -/
lemma count2_card_of (M R : ℝ) (B2 : ℕ)
    (hB2 : ∀ x : Vec2, |x.1| ≤ M → |x.2| ≤ M → ∀ i : Site omP, distSq (sitePos omP i) x ≤ R ^ 2 →
      -(B2 : ℤ) ≤ i.blk ∧ i.blk < (B2 : ℤ) ∧ -(B2 : ℤ) ≤ i.horz ∧ i.horz < (B2 : ℤ))
    (x : Vec2) (hx1 : |x.1| ≤ M) (hx2 : |x.2| ≤ M) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ballCount (Sigma7Packing omP) x ρ =
      ((siteBox omP B2).filter (fun i => distSq (sitePos omP i) x ≤ ρ ^ 2)).card := by
  classical
  have hset : ballSet (Sigma7Packing omP) x ρ =
      sitePos omP '' ((siteBox omP B2).filter (fun i => distSq (sitePos omP i) x ≤ ρ ^ 2) : Set (Site omP)) := by
    ext p
    simp only [ballSet, Sigma7Packing, closedDisk, Set.mem_inter_iff, Set.mem_range,
      Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, mem_siteBox]
    constructor
    · rintro ⟨⟨i, rfl⟩, hd⟩
      exact ⟨i, ⟨hB2 x hx1 hx2 i (le_trans hd (by nlinarith)), hd⟩, rfl⟩
    · rintro ⟨i, ⟨_, hd⟩, rfl⟩
      exact ⟨⟨i, rfl⟩, hd⟩
  unfold ballCount
  rw [hset, Set.ncard_image_of_injective _ (sitePos_injective omP), Set.ncard_coe_finset]

/-- Radius of the slice of the ball by the plane `n`. -/
def rhoN (R y : ℝ) (n : ℤ) : ℝ := Real.sqrt (R ^ 2 - (Y3 n - y) ^ 2)

/-- **Ball count = sum of in-plane disk counts.** -/
theorem ballCount3_eq_planes (M R : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R) (B : ℕ) (hB : M + R ≤ B)
    (z : Vec3) (hz : z ∈ box3 M) :
    (ballCount3 lam3D z R : ℝ) = ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
      if (Y3 n - z.1) ^ 2 ≤ R ^ 2 then (ballCount (Sigma7Packing omP) z.2 (rhoN R z.1 n) : ℝ) else 0 := by
  obtain ⟨B2, hB2, _⟩ := uniform_box_bound omP M R hM hR
  classical
  rw [ballCount3_eq_sum_of M R hR B2 hB2 B hB z hz]
  apply Finset.sum_congr rfl
  intro n _
  obtain ⟨⟨hy1, hy2⟩, ⟨⟨hu1, hu2⟩, ⟨hu3, hu4⟩⟩⟩ := hz
  rw [Finset.sum_boole]
  split_ifs with hn
  · have hρ2 : rhoN R z.1 n ^ 2 = R ^ 2 - (Y3 n - z.1) ^ 2 := by
      unfold rhoN; exact Real.sq_sqrt (by linarith)
    have hρR : rhoN R z.1 n ≤ R := by
      unfold rhoN
      have := Real.sqrt_le_sqrt (show R ^ 2 - (Y3 n - z.1) ^ 2 ≤ R ^ 2 by nlinarith [sq_nonneg (Y3 n - z.1)])
      rwa [Real.sqrt_sq hR] at this
    rw [count2_card_of M R B2 hB2 z.2 (abs_le.mpr ⟨hu1, hu2⟩) (abs_le.mpr ⟨hu3, hu4⟩) (rhoN R z.1 n)
      (Real.sqrt_nonneg _) hρR, hρ2]
    congr 2
    apply Finset.filter_congr
    intro i _
    unfold dist3Sq; simp only
    constructor <;> intro h <;> linarith
  · push_neg at hn
    rw [Finset.filter_false_of_mem]
    · simp
    · intro i _ h
      unfold dist3Sq at h; simp only at h
      have := distSq_nonneg (sitePos omP i) z.2
      linarith

/-! ### Counting planes near a height -/

lemma Y3_succ_ge (n : ℤ) : Y3 n + 1 ≤ Y3 (n + 1) := by
  rcases lt_trichotomy n (-1) with h | h | h
  · simp only [Y3, if_neg (show ¬ 0 ≤ n by omega), if_neg (show ¬ 0 ≤ n + 1 by omega)]
    rw [show (-n).toNat = (-(n + 1)).toNat + 1 by omega, TP_succ]
    linarith [ellP_ge_one (uP (-(n + 1)).toNat)]
  · subst h
    simp only [Y3]; norm_num
    rw [show (1 : ℕ) = 0 + 1 from rfl, TP_succ, TP_zero]; linarith [ellP_ge_one (uP 0)]
  · simp only [Y3, if_pos (show 0 ≤ n by omega), if_pos (show 0 ≤ n + 1 by omega)]
    rw [show (n + 1).toNat = n.toNat + 1 by omega, TP_succ]
    linarith [ellP_ge_one (uP n.toNat)]

lemma Y3_sub_ge (a b : ℤ) (h : a ≤ b) : ((b - a : ℤ) : ℝ) ≤ Y3 b - Y3 a := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have := Y3_succ_ge (a + k)
    have ih' := ih (by omega)
    push_cast at ih' ⊢
    rw [show a + ((k : ℤ) + 1) = a + k + 1 by ring]
    linarith

lemma card_near (B : ℕ) (y R : ℝ) (hR : 0 ≤ R) :
    (((Finset.Icc (-(B : ℤ)) B).filter (fun n => (Y3 n - y) ^ 2 ≤ R ^ 2)).card : ℝ) ≤ 2 * R + 1 := by
  classical
  set F := (Finset.Icc (-(B : ℤ)) B).filter (fun n => (Y3 n - y) ^ 2 ≤ R ^ 2)
  rcases F.eq_empty_or_nonempty with hF | hF
  · rw [hF]; simp; linarith
  set a := F.min' hF
  have habs : ∀ n ∈ F, |Y3 n - y| ≤ R := by
    intro n hn
    have := (Finset.mem_filter.mp hn).2
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]; exact Real.sqrt_le_sqrt this
  have hsub : F ⊆ Finset.Icc a (a + ⌊2 * R⌋₊) := by
    intro n hn
    have ha := F.min'_le n hn
    have h1 := Y3_sub_ge a n ha
    have h2 := abs_le.mp (habs n hn); have h3 := abs_le.mp (habs a (F.min'_mem hF))
    have h4 : ((n - a : ℤ) : ℝ) ≤ 2 * R := by linarith
    have h6 : ((n - a : ℤ) : ℝ) < ((⌊2 * R⌋₊ : ℕ) : ℝ) + 1 := lt_of_le_of_lt h4 (Nat.lt_floor_add_one _)
    have h5 : n - a < (⌊2 * R⌋₊ : ℤ) + 1 := by exact_mod_cast h6
    simp only [Finset.mem_Icc]; constructor <;> omega
  have := Finset.card_le_card hsub
  rw [Int.card_Icc, show a + (⌊2 * R⌋₊ : ℤ) + 1 - a = (⌊2 * R⌋₊ : ℤ) + 1 by ring] at this
  have h7 : (F.card : ℝ) ≤ (⌊2 * R⌋₊ : ℝ) + 1 := by
    have : F.card ≤ ⌊2 * R⌋₊ + 1 := by omega
    exact_mod_cast this
  have := Nat.floor_le (show 0 ≤ 2 * R by linarith)
  linarith

/-! ### Slices and the variance lower bound -/

lemma integrableOn_slice (M R c y : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R) (hy : |y| ≤ M) :
    IntegrableOn (fun u : Vec2 => ((ballCount3 lam3D (y, u) R : ℝ) - c) ^ 2) (sqBox M) := by
  obtain ⟨B2, hB2, _⟩ := uniform_box_bound omP M R hM hR
  set B := ⌈M + R⌉₊
  have hB : M + R ≤ B := Nat.le_ceil _
  set g : Vec2 → ℝ := fun u => ((∑ n ∈ Finset.Icc (-(B : ℤ)) B, ∑ i ∈ siteBox omP B2,
    if dist3Sq (Y3 n, sitePos omP i) (y, u) ≤ R ^ 2 then (1 : ℝ) else 0) - c) ^ 2
  have hgm : Measurable g := by
    have : Measurable (fun u : Vec2 => ∑ n ∈ Finset.Icc (-(B : ℤ)) B, ∑ i ∈ siteBox omP B2,
        if dist3Sq (Y3 n, sitePos omP i) (y, u) ≤ R ^ 2 then (1 : ℝ) else 0) :=
      Finset.measurable_sum _ (fun n _ => Finset.measurable_sum _ (fun i _ =>
        (measurable_ind3 _ R).comp (measurable_const.prodMk measurable_id)))
    exact (this.sub measurable_const).pow_const 2
  set Nm : ℝ := ((Finset.Icc (-(B : ℤ)) B).card : ℝ) * (siteBox omP B2).card
  have hgb : ∀ u, ‖g u‖ ≤ (Nm + |c|) ^ 2 := by
    intro u
    set Sx := ∑ n ∈ Finset.Icc (-(B : ℤ)) B, ∑ i ∈ siteBox omP B2,
        (if dist3Sq (Y3 n, sitePos omP i) (y, u) ≤ R ^ 2 then (1 : ℝ) else 0)
    have h0 : 0 ≤ Sx := Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num))
    have h1 : Sx ≤ Nm := by
      calc Sx ≤ ∑ n ∈ Finset.Icc (-(B : ℤ)) B, ∑ i ∈ siteBox omP B2, (1 : ℝ) :=
            Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun i _ => by split_ifs <;> norm_num))
        _ = Nm := by simp [Nm]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have : |Sx - c| ≤ Nm + |c| := by
      have := abs_sub Sx c; rw [abs_of_nonneg h0] at this; linarith
    have := abs_le.mp this
    nlinarith
  have hmeas : MeasurableSet (sqBox M) := measurableSet_Icc.prod measurableSet_Icc
  have hfin : volume (sqBox M) < ⊤ := by
    unfold sqBox; rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp only [Real.volume_Icc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hgi : IntegrableOn g (sqBox M) :=
    IntegrableOn.of_bound hfin hgm.aestronglyMeasurable ((Nm + |c|) ^ 2) (ae_of_all _ hgb)
  refine hgi.congr_fun (fun u hu => ?_) hmeas
  have hz : ((y, u) : Vec3) ∈ box3 M := ⟨abs_le.mp hy, hu⟩
  simp only [g, ballCount3_eq_sum_of M R hR B2 hB2 B hB (y, u) hz]

lemma mu2_sum_eq (R y : ℝ) (B : ℕ) (hR : 0 ≤ R) :
    ∑ n ∈ (Finset.Icc (-(B : ℤ)) B).filter (fun n => (Y3 n - y) ^ 2 ≤ R ^ 2), mu2 (rhoN R y n) =
      kap2 * Svert R B y := by
  unfold Svert
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro n _
  split_ifs with h
  · rw [mu2_eq (rhoN R y n) (Real.sqrt_nonneg _)]
    unfold rhoN Gz
    rw [Real.sq_sqrt (by linarith), max_eq_left (by linarith)]
  · unfold Gz; rw [max_eq_right (by push_neg at h; linarith)]; ring

set_option maxHeartbeats 4000000 in
/-- **Inner (in-plane) lower bound at a fixed height.** -/
theorem inner_lower (M R c y Bh : ℝ) (hM : 0 < M) (hR : 0 ≤ R) (hy : |y| ≤ M) (B : ℕ) (hB : M + R ≤ B)
    (hplane : ∀ ρ, 0 ≤ ρ → ρ ≤ R → boxSpatialVar (Sigma7Packing omP) M ρ (mu2 ρ) ≤ Bh) :
    (2 * M) ^ 2 * ((kap2 * Svert R B y - c) ^ 2 / 2 - (2 * R + 1) ^ 2 * Bh) ≤
      ∫ u in sqBox M, ((ballCount3 lam3D (y, u) R : ℝ) - c) ^ 2 := by
  classical
  set F := (Finset.Icc (-(B : ℤ)) B).filter (fun n => (Y3 n - y) ^ 2 ≤ R ^ 2) with hF
  set e : ℤ → Vec2 → ℝ := fun n u => (ballCount (Sigma7Packing omP) u (rhoN R y n) : ℝ) - mu2 (rhoN R y n)
  set a := kap2 * Svert R B y - c
  have hmeas : MeasurableSet (sqBox M) := measurableSet_Icc.prod measurableSet_Icc
  have hfin : volume (sqBox M) ≠ ⊤ := by
    unfold sqBox; rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hvol : (volume : Measure Vec2).real (sqBox M) = (2 * M) ^ 2 := sqBox_real_volume M hM.le
  have hρ : ∀ n ∈ F, 0 ≤ rhoN R y n ∧ rhoN R y n ≤ R := by
    intro n hn
    have h := (Finset.mem_filter.mp hn).2
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    unfold rhoN
    have := Real.sqrt_le_sqrt (show R ^ 2 - (Y3 n - y) ^ 2 ≤ R ^ 2 by nlinarith [sq_nonneg (Y3 n - y)])
    rwa [Real.sqrt_sq hR] at this
  -- `Bh ≥ 0`
  have hBh : 0 ≤ Bh := by
    have := hplane 0 le_rfl hR
    refine le_trans ?_ this
    unfold boxSpatialVar
    exact mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
      (fun x _ => sq_nonneg _))
  -- integrability of each plane error
  have he_int : ∀ n ∈ F, IntegrableOn (fun u => e n u ^ 2) (sqBox M) := by
    intro n hn
    have := integrableOn_ballCount_sub_sq omP M (rhoN R y n) (mu2 (rhoN R y n)) hM.le (hρ n hn).1
    exact this
  have he_bd : ∀ n ∈ F, ∫ u in sqBox M, e n u ^ 2 ≤ (2 * M) ^ 2 * Bh := by
    intro n hn
    have h := hplane _ (hρ n hn).1 (hρ n hn).2
    unfold boxSpatialVar at h
    have hM2 : 0 < (2 * M) ^ 2 := by positivity
    have e1 : Set.Icc (-M) M ×ˢ Set.Icc (-M) M = sqBox M := rfl
    rw [e1] at h
    have := mul_le_mul_of_nonneg_left h hM2.le
    rw [← mul_assoc, mul_one_div_cancel hM2.ne', one_mul] at this
    exact this
  -- pointwise inequality on the box
  have hpt : ∀ u ∈ sqBox M, a ^ 2 / 2 - (F.card : ℝ) * ∑ n ∈ F, e n u ^ 2 ≤
      ((ballCount3 lam3D (y, u) R : ℝ) - c) ^ 2 := by
    intro u hu
    have hz : ((y, u) : Vec3) ∈ box3 M := ⟨abs_le.mp hy, hu⟩
    rw [ballCount3_eq_planes M R hM.le hR B hB (y, u) hz]
    simp only
    rw [← Finset.sum_filter]
    have hsplit : ∑ n ∈ F, (ballCount (Sigma7Packing omP) u (rhoN R y n) : ℝ) - c = a + ∑ n ∈ F, e n u := by
      simp only [a, e, Finset.sum_sub_distrib, ← mu2_sum_eq R y B hR]; ring
    rw [hsplit]
    have hcs := sq_sum_le_card_mul_sum_sq (s := F) (f := fun n => e n u)
    nlinarith [sq_nonneg (a + 2 * ∑ n ∈ F, e n u)]
  have hrhs_int : IntegrableOn (fun u => a ^ 2 / 2 - (F.card : ℝ) * ∑ n ∈ F, e n u ^ 2) (sqBox M) :=
    (integrableOn_const hfin).sub ((integrable_finsetSum F (fun n hn => he_int n hn)).const_mul _)
  have hmono := setIntegral_mono_on hrhs_int (integrableOn_slice M R c y hM.le hR hy) hmeas hpt
  rw [integral_sub (integrableOn_const hfin) ((integrable_finsetSum F (fun n hn => he_int n hn)).const_mul _),
    setIntegral_const, hvol, smul_eq_mul, MeasureTheory.integral_const_mul,
    integral_finsetSum F (fun n hn => he_int n hn)] at hmono
  have hsum : ∑ n ∈ F, ∫ u in sqBox M, e n u ^ 2 ≤ (F.card : ℝ) * ((2 * M) ^ 2 * Bh) := by
    calc ∑ n ∈ F, ∫ u in sqBox M, e n u ^ 2 ≤ ∑ _n ∈ F, (2 * M) ^ 2 * Bh := Finset.sum_le_sum he_bd
      _ = _ := by simp
  have hcard := card_near B y R hR
  have hF0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have hc2 : (F.card : ℝ) * ((F.card : ℝ) * ((2 * M) ^ 2 * Bh)) ≤ (2 * R + 1) ^ 2 * ((2 * M) ^ 2 * Bh) := by
    have h0 : 0 ≤ (2 * M) ^ 2 * Bh := by positivity
    have : (F.card : ℝ) * (F.card : ℝ) ≤ (2 * R + 1) ^ 2 := by nlinarith
    nlinarith
  have : (F.card : ℝ) * ∑ n ∈ F, ∫ u in sqBox M, e n u ^ 2 ≤ (2 * R + 1) ^ 2 * ((2 * M) ^ 2 * Bh) :=
    le_trans (mul_le_mul_of_nonneg_left hsum hF0) hc2
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **Box variance ≥ half the vertical part minus the in-plane errors.** -/
theorem boxVar3_lower (M R c Bh : ℝ) (hM : 0 < M) (hR : 0 ≤ R) (B : ℕ) (hB : M + R ≤ B)
    (hplane : ∀ ρ, 0 ≤ ρ → ρ ≤ R → boxSpatialVar (Sigma7Packing omP) M ρ (mu2 ρ) ≤ Bh) :
    (1 / (2 * M) * ∫ y in (-M)..M, (kap2 * Svert R B y - c) ^ 2) / 2 - (2 * R + 1) ^ 2 * Bh ≤
      boxVar3 lam3D M R c := by
  have hint := integrableOn_ballCount3 M R c hM.le hR
  unfold boxVar3
  unfold box3 at hint ⊢
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]
  have hinner : IntegrableOn (fun y => ∫ u in sqBox M, ((ballCount3 lam3D (y, u) R : ℝ) - c) ^ 2)
      (Set.Icc (-M) M) := by
    have h1 : Integrable (fun z : Vec3 => ((ballCount3 lam3D z R : ℝ) - c) ^ 2)
        (((volume : Measure ℝ).restrict (Set.Icc (-M) M)).prod ((volume : Measure Vec2).restrict (sqBox M))) := by
      rw [Measure.prod_restrict]; exact hint
    exact h1.integral_prod_left
  set G : ℝ → ℝ := fun y => (2 * M) ^ 2 * ((kap2 * Svert R B y - c) ^ 2 / 2 - (2 * R + 1) ^ 2 * Bh)
  have hGc : Continuous G := by
    simp only [G]
    exact continuous_const.mul ((((continuous_const.mul (Svert_continuous R B)).sub continuous_const).pow 2).div_const 2
      |>.sub continuous_const)
  have hmono := setIntegral_mono_on (hGc.integrableOn_Icc) hinner measurableSet_Icc
    (fun y hy => inner_lower M R c y Bh hM hR (abs_le.mpr hy) B hB hplane)
  -- evaluate the left side
  have hsq : Continuous (fun y => (kap2 * Svert R B y - c) ^ 2) :=
    ((continuous_const.mul (Svert_continuous R B)).sub continuous_const).pow 2
  have eG : ∫ y in Set.Icc (-M) M, G y =
      (2 * M) ^ 2 * ((∫ y in (-M)..M, (kap2 * Svert R B y - c) ^ 2) / 2 - 2 * M * ((2 * R + 1) ^ 2 * Bh)) := by
    simp only [G]
    rw [MeasureTheory.integral_const_mul, integral_sub ((hsq.div_const 2).integrableOn_Icc)
      (continuous_const.integrableOn_Icc), setIntegral_const, Real.volume_real_Icc_of_le (by linarith),
      integral_div, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), smul_eq_mul]
    ring
  rw [eG] at hmono
  have hM3 : 0 < (2 * M) ^ 3 := by positivity
  have := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / (2 * M) ^ 3)
  have e2 : 1 / (2 * M) ^ 3 * ((2 * M) ^ 2 * ((∫ y in (-M)..M, (kap2 * Svert R B y - c) ^ 2) / 2 -
      2 * M * ((2 * R + 1) ^ 2 * Bh))) =
      (1 / (2 * M) * ∫ y in (-M)..M, (kap2 * Svert R B y - c) ^ 2) / 2 - (2 * R + 1) ^ 2 * Bh := by
    field_simp
  rw [e2] at this
  exact this

end

end TorquatoStillinger
