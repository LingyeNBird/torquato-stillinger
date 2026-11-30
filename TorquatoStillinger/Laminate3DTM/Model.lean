module

public import TorquatoStillinger.Laminate3D.Model
public import TorquatoStillinger.Laminate3DTM.VerticalTM
public import TorquatoStillinger.NonPisot.BlockReduce

@[expose] public section


/-!
# The 3D Thue–Morse laminate and its ball counts

Copies of the periodic Σ7 laminate at heights `Y3 n = blockBaseY omegaTM n`. Mirrors
`Laminate3D/Model.lean` (generic definitions `ballCount3`, `boxVar3`, `IsHyperuniform3` reused).
-/

namespace TorquatoStillinger.TM3

noncomputable section

open MeasureTheory Set Finset

/-- Plane heights. -/
def Y3 (n : ℤ) : ℝ := Y n

lemma Y3_strictMono : StrictMono Y3 := blockBaseY_strictMono omegaTM

lemma blockHeight_ge_one (b : Bool) : 1 ≤ blockHeight b := by
  cases b
  · show 1 ≤ hA; linarith [hA_gt]
  · show 1 ≤ hB; linarith [hB_gt]

lemma Y3_succ_ge (n : ℤ) : Y3 n + 1 ≤ Y3 (n + 1) := by
  unfold Y3 Y; rw [blockBaseY_succ]; linarith [blockHeight_ge_one (omegaTM n)]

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

lemma Y3_zero : Y3 0 = 0 := by simp [Y3, Y]

lemma abs_Y3_ge (n : ℤ) : (|n| : ℝ) ≤ |Y3 n| := by
  rcases le_total 0 n with h | h
  · have := Y3_sub_ge 0 n h
    rw [Y3_zero] at this; push_cast at this
    rw [abs_of_nonneg (by exact_mod_cast h)]
    linarith [le_abs_self (Y3 n)]
  · have := Y3_sub_ge n 0 h
    rw [Y3_zero] at this; push_cast at this
    rw [abs_of_nonpos (by exact_mod_cast h)]
    linarith [neg_le_abs (Y3 n)]

/-- Vertical kernel sum. -/
def Svert (R : ℝ) (B : ℕ) (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc (-(B : ℤ)) B, Gz R (Y3 n - y)

/-- The 3D laminate. -/
def lam3D : Set Vec3 := Set.range (fun p : ℤ × Site omP => (Y3 p.1, sitePos omP p.2))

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
    simp only [lam3D, Set.mem_inter_iff, Set.mem_range, Set.mem_ofPred_eq, Set.mem_image,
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
      Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, mem_siteBox]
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

end

end TorquatoStillinger.TM3
