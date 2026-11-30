import TorquatoStillinger.Laminate3D.Planes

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

end

end TorquatoStillinger
