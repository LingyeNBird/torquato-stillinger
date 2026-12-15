module

public import TorquatoStillinger.Laminate3DGeneric.Vertical
public import TorquatoStillinger.Kendall.Box
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Generic 3D crystal laminate model and horizontal–vertical variance decomposition

Given arbitrary positive block heights `ℓ_a, ℓ_b > 0`, arbitrary finite lists of internal plane
elevations `0 ≤ τ < ℓ_x` (allowing multiple sphere orbits at the same elevation, as in 3D Σ7-twist
FCC `{111}` layers), arbitrary per-plane horizontal shifts `s_{x,r} ∈ ℝ²`, and any 2D rectangular
crystal `bs + T₁ℤ × T₂ℤ`, this module defines the 3D layered point set `lam3D C` stacked along the
two-sided fixed point of `a ↦ a^5 b, b ↦ ab`, proves:

1. **Shift-uniform Kendall bound** (`shifted_crystal_bound_lin`): for every shift `s ∈ ℝ²`, every
   radius `ρ ≥ 0`, and every box size `M ≥ max T₁ T₂`,
   `boxSpatialVar (latticeSet (shiftBasis C.bs s) C.T₁ C.T₂) M ρ (κ C * ρ²) ≤ C_lin * ρ + C_const`
   with constants completely independent of `s`.
2. **Plane-slice decomposition** (`ballCount3_eq_planes`): on `box3 M`, the 3D ball count equals the
   sum of the 2D shifted-crystal disk counts across all active planes.
3. **Horizontal–vertical variance lower bound** (`boxVar3_lower_generic`):
   `(1 / (2 M) ∫_{-M}^M (κ C * SvertG C.blk R B y - c)² dy) / 2 - (cAct C.blk R)² * Bh ≤ boxVar3`.
-/

namespace TorquatoStillinger.Generic3D

noncomputable section

open MeasureTheory Set Finset Real

/-! ### 1. Basic 3D geometry and hyperuniformity predicate -/

abbrev Vec3 := ℝ × Vec2

def dist3Sq (w z : Vec3) : ℝ := (w.1 - z.1) ^ 2 + distSq w.2 z.2

def sqBox (M : ℝ) : Set Vec2 := Set.Icc (-M) M ×ˢ Set.Icc (-M) M

def box3 (M : ℝ) : Set Vec3 := Set.Icc (-M) M ×ˢ sqBox M

def ballCount3 (X : Set Vec3) (z : Vec3) (R : ℝ) : ℕ :=
  (X ∩ {w | dist3Sq w z ≤ R ^ 2}).ncard

def boxVar3 (X : Set Vec3) (M R μ : ℝ) : ℝ :=
  1 / (2 * M) ^ 3 * ∫ z in box3 M, ((ballCount3 X z R : ℝ) - μ) ^ 2

/-- Deterministic hyperuniformity in three dimensions (window volume `∝ R³`). -/
def IsHyperuniform3 (X : Set Vec3) : Prop :=
  ∃ μ : ℝ → ℝ, ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M₀ : ℝ,
    ∃ M ≥ M₀, boxVar3 X M R (μ R) ≤ ε * R ^ 3

lemma sqBox_real_volume (M : ℝ) (hM : 0 ≤ M) :
    (volume : Measure Vec2).real (sqBox M) = (2 * M) ^ 2 := by
  unfold sqBox
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  ring

lemma sqBox_measure_ne_top (M : ℝ) : volume (sqBox M) ≠ ⊤ := by
  unfold sqBox
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) (by simp)

lemma sq_sub_le_two_mul (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

/-! ### 2. Crystal laminate specification -/

/-- Specification of a generic 3D laminate built from two blocks `a, b` stacked along the
substitution `a ↦ a^5 b, b ↦ ab`, where each internal plane carries a horizontally shifted copy of
the 2D rectangular crystal `bs + T₁ℤ × T₂ℤ`. Multiple entries in `blk.offs x` may share the same
vertical elevation `τ` (e.g. multiple sphere orbits within a single FCC `{111}` layer), provided
their shifted 2D crystal translates are disjoint (`hdisj`). -/
structure CrystalLaminateData where
  blk : BlockData
  shifts : (x : Bool) → Fin (blk.offs x).length → Vec2
  bs : Finset (ℝ × ℝ)
  hbs : bs.Nonempty
  T₁ : ℝ
  T₂ : ℝ
  hT₁ : 0 < T₁
  hT₂ : 0 < T₂
  hinj : LatInj bs T₁ T₂
  hdisj : ∀ (x : Bool) (r₁ r₂ : Fin (blk.offs x).length),
    ∀ b₁ ∈ bs, ∀ b₂ ∈ bs, ∀ (m₁ m₂ m₁' m₂' : ℤ),
    (blk.offs x)[r₁] = (blk.offs x)[r₂] →
    (((shifts x r₁).1 + b₁.1 + m₁ * T₁, (shifts x r₁).2 + b₁.2 + m₂ * T₂) : Vec2) =
    ((shifts x r₂).1 + b₂.1 + m₁' * T₁, (shifts x r₂).2 + b₂.2 + m₂' * T₂) →
    r₁ = r₂ ∧ b₁ = b₂ ∧ m₁ = m₁' ∧ m₂ = m₂'

/-- Planar density constant `κ = |bs| π / (T₁ T₂)` (expected in-plane disk count per unit `ρ²`). -/
def kapPlane (C : CrystalLaminateData) : ℝ :=
  (C.bs.card : ℝ) * Real.pi / (C.T₁ * C.T₂)

lemma kapPlane_pos (C : CrystalLaminateData) : 0 < kapPlane C := by
  unfold kapPlane
  have hcard : (0 : ℝ) < (C.bs.card : ℝ) := by exact_mod_cast C.hbs.card_pos
  have hT₁ := C.hT₁; have hT₂ := C.hT₂
  positivity

/-- Expected disk count of a single crystal plane at radius `ρ`. -/
def muPlane (C : CrystalLaminateData) (ρ : ℝ) : ℝ := kapPlane C * ρ ^ 2

lemma muPlane_eq_crystal (C : CrystalLaminateData) (ρ : ℝ) :
    muPlane C ρ = (C.bs.card : ℝ) * (Real.pi * ρ ^ 2) / (C.T₁ * C.T₂) := by
  unfold muPlane kapPlane; ring

/-! ### 3. Shifted crystals and shift-uniform Kendall bound -/

/-- Translate every basis vector by `s ∈ ℝ²`. -/
def shiftBasis (bs : Finset (ℝ × ℝ)) (s : Vec2) : Finset (ℝ × ℝ) :=
  bs.image (fun b => (b.1 + s.1, b.2 + s.2))

lemma shiftBasis_card (bs : Finset (ℝ × ℝ)) (s : Vec2) : (shiftBasis bs s).card = bs.card := by
  unfold shiftBasis
  apply Finset.card_image_of_injective
  intro a b h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (by linarith) (by linarith)

lemma shiftBasis_latInj {bs : Finset (ℝ × ℝ)} {T₁ T₂ : ℝ} (hinj : LatInj bs T₁ T₂) (s : Vec2) :
    LatInj (shiftBasis bs s) T₁ T₂ := by
  intro b hb b' hb' m₁ m₂ m₁' m₂' heq
  simp only [shiftBasis, Finset.mem_image] at hb hb'
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  obtain ⟨b₀', hb₀', rfl⟩ := hb'
  simp only [Prod.mk.injEq] at heq
  have h0 : ((b₀.1 + m₁ * T₁, b₀.2 + m₂ * T₂) : ℝ × ℝ) = (b₀'.1 + m₁' * T₁, b₀'.2 + m₂' * T₂) :=
    Prod.ext (by linarith [heq.1]) (by linarith [heq.2])
  obtain ⟨hbb, hm1, hm2⟩ := hinj b₀ hb₀ b₀' hb₀' m₁ m₂ m₁' m₂' h0
  exact ⟨by rw [hbb], hm1, hm2⟩

/-- Choose a truncation index `K` capturing all crystal points within radius `ρ`. -/
def crystalK (bs : Finset (ℝ × ℝ)) (T₁ T₂ ρ : ℝ) : ℕ :=
  let B := ∑ b ∈ bs, (|b.1| + |b.2|)
  ⌈(ρ + B) / T₁⌉₊ + ⌈(ρ + B) / T₂⌉₊

lemma crystalK_spec {bs : Finset (ℝ × ℝ)} {T₁ T₂ ρ : ℝ} (h1 : 0 < T₁) (h2 : 0 < T₂) :
    ∀ b ∈ bs, ρ + |b.1| ≤ (crystalK bs T₁ T₂ ρ : ℝ) * T₁ ∧
              ρ + |b.2| ≤ (crystalK bs T₁ T₂ ρ : ℝ) * T₂ := by
  intro b hb
  set B := ∑ b' ∈ bs, (|b'.1| + |b'.2|)
  have hB : |b.1| ≤ B ∧ |b.2| ≤ B := by
    have hle := Finset.single_le_sum (f := fun b' : ℝ × ℝ => |b'.1| + |b'.2|)
      (fun b' _ => by positivity) hb
    exact ⟨by linarith [abs_nonneg b.2], by linarith [abs_nonneg b.1]⟩
  have hK1 : ρ + B ≤ (crystalK bs T₁ T₂ ρ : ℝ) * T₁ := by
    have hc := Nat.le_ceil ((ρ + B) / T₁)
    rw [div_le_iff₀ h1] at hc
    have hle : (⌈(ρ + B) / T₁⌉₊ : ℝ) ≤ (crystalK bs T₁ T₂ ρ : ℝ) := by
      unfold crystalK; dsimp only; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) ⌈(ρ + B) / T₂⌉₊]
    nlinarith
  have hK2 : ρ + B ≤ (crystalK bs T₁ T₂ ρ : ℝ) * T₂ := by
    have hc := Nat.le_ceil ((ρ + B) / T₂)
    rw [div_le_iff₀ h2] at hc
    have hle : (⌈(ρ + B) / T₂⌉₊ : ℝ) ≤ (crystalK bs T₁ T₂ ρ : ℝ) := by
      unfold crystalK; dsimp only; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) ⌈(ρ + B) / T₁⌉₊]
    nlinarith
  exact ⟨by linarith [hB.1], by linarith [hB.2]⟩

lemma integrableOn_crystal_sub_sq {bs : Finset (ℝ × ℝ)} {T₁ T₂ ρ M c : ℝ}
    (h1 : 0 < T₁) (h2 : 0 < T₂) (hρ : 0 ≤ ρ) (hinj : LatInj bs T₁ T₂) :
    IntegrableOn (fun u : Vec2 => ((ballCount (latticeSet bs T₁ T₂) u ρ : ℝ) - c) ^ 2) (sqBox M) := by
  set K := crystalK bs T₁ T₂ ρ
  have hKc := crystalK_spec (bs := bs) (ρ := ρ) h1 h2
  have heq : ∀ u : Vec2, ((ballCount (latticeSet bs T₁ T₂) u ρ : ℝ) - c) ^ 2 =
      (cKc bs T₁ T₂ ρ K (Int.fract (u.1 / T₁)) (Int.fract (u.2 / T₂)) - c) ^ 2 := fun u => by
    rw [ballCount_crystal h1 h2 hρ hinj hKc u]
  simp_rw [heq]
  have hm : Measurable (fun u : Vec2 =>
      (cKc bs T₁ T₂ ρ K (Int.fract (u.1 / T₁)) (Int.fract (u.2 / T₂)) - c) ^ 2) := by
    have hfr : Measurable (fun u : Vec2 => (Int.fract (u.1 / T₁), Int.fract (u.2 / T₂))) :=
      (measurable_fract.comp (measurable_fst.div_const T₁)).prodMk
        (measurable_fract.comp (measurable_snd.div_const T₂))
    exact ((cK_meas (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K)).comp hfr
      |>.sub measurable_const).pow_const 2
  set Cbd : ℝ := ((bs.card : ℝ) * ((2 * K + 1) * (2 * K + 1)) + |c|) ^ 2
  refine box_integrableOn _ hm Cbd (fun u => ?_) (-M) M (-M) M
  have hcb := cK_bounds (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K)
    (Int.fract (u.1 / T₁)) (Int.fract (u.2 / T₂))
  rw [abs_of_nonneg (sq_nonneg _)]
  have habs : |cKc bs T₁ T₂ ρ K (Int.fract (u.1 / T₁)) (Int.fract (u.2 / T₂)) - c| ≤
      (bs.card : ℝ) * ((2 * K + 1) * (2 * K + 1)) + |c| := by
    have := abs_sub (cKc bs T₁ T₂ ρ K (Int.fract (u.1 / T₁)) (Int.fract (u.2 / T₂))) c
    rw [abs_of_nonneg hcb.1] at this
    linarith
  have hle := abs_le.mp habs
  nlinarith

lemma ballCount_crystal_mono {bs : Finset (ℝ × ℝ)} {T₁ T₂ ρ₁ ρ₂ : ℝ}
    (h1 : 0 < T₁) (h2 : 0 < T₂) (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (hinj : LatInj bs T₁ T₂)
    (u : Vec2) :
    (ballCount (latticeSet bs T₁ T₂) u ρ₁ : ℝ) ≤ ballCount (latticeSet bs T₁ T₂) u ρ₂ := by
  set K := crystalK bs T₁ T₂ ρ₂
  have hKc2 := crystalK_spec (bs := bs) (ρ := ρ₂) h1 h2
  have hKc1 : ∀ b ∈ bs, ρ₁ + |b.1| ≤ (K : ℝ) * T₁ ∧ ρ₁ + |b.2| ≤ (K : ℝ) * T₂ := fun b hb =>
    ⟨by linarith [(hKc2 b hb).1], by linarith [(hKc2 b hb).2]⟩
  rw [ballCount_crystal h1 h2 hρ₁ hinj hKc1 u,
      ballCount_crystal h1 h2 (le_trans hρ₁ hρ₁₂) hinj hKc2 u]
  unfold cKc
  refine Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun m₁ _ => Finset.sum_le_sum (fun m₂ _ => ?_)))
  unfold psiD
  split_ifs with hA hB
  · exact le_rfl
  · exfalso; apply hB; exact le_trans hA (by nlinarith)
  · norm_num
  · exact le_rfl

/-- Small-radius comparison for any shifted crystal plane. -/
lemma small_radius_cmp_crystal (C : CrystalLaminateData) (s : Vec2) {ρ R0 M : ℝ}
    (hρ : 0 ≤ ρ) (hρR : ρ ≤ R0) (hM0 : 0 < M) :
    boxSpatialVar (latticeSet (shiftBasis C.bs s) C.T₁ C.T₂) M ρ (muPlane C ρ) ≤
      4 * boxSpatialVar (latticeSet (shiftBasis C.bs s) C.T₁ C.T₂) M R0 (muPlane C R0) +
        6 * muPlane C R0 ^ 2 := by
  set X := latticeSet (shiftBasis C.bs s) C.T₁ C.T₂
  have hinj' := shiftBasis_latInj C.hinj s
  have hR0 : 0 ≤ R0 := le_trans hρ hρR
  have hmu : muPlane C ρ ≤ muPlane C R0 := by
    unfold muPlane
    exact mul_le_mul_of_nonneg_left (by nlinarith) (kapPlane_pos C).le
  have hmuρ : 0 ≤ muPlane C ρ := mul_nonneg (kapPlane_pos C).le (sq_nonneg _)
  have hpt : ∀ u ∈ sqBox M, ((ballCount X u ρ : ℝ) - muPlane C ρ) ^ 2 ≤
      4 * ((ballCount X u R0 : ℝ) - muPlane C R0) ^ 2 + 6 * muPlane C R0 ^ 2 := by
    intro u _
    have hN0 : (0 : ℝ) ≤ ballCount X u ρ := Nat.cast_nonneg _
    have hN := ballCount_crystal_mono C.hT₁ C.hT₂ hρ hρR hinj' u
    have h1 : ((ballCount X u ρ : ℝ) - muPlane C ρ) ^ 2 ≤
        2 * (ballCount X u R0 : ℝ) ^ 2 + 2 * muPlane C R0 ^ 2 := by
      have := sq_sub_le_two_mul (ballCount X u ρ : ℝ) (muPlane C ρ)
      nlinarith
    have h2 := sq_sub_le_two_mul ((ballCount X u R0 : ℝ) - muPlane C R0) (-muPlane C R0)
    nlinarith
  have hint1 := integrableOn_crystal_sub_sq (M := M) (c := muPlane C ρ) C.hT₁ C.hT₂ hρ hinj'
  have hint2 := integrableOn_crystal_sub_sq (M := M) (c := muPlane C R0) C.hT₁ C.hT₂ hR0 hinj'
  have hbox : MeasurableSet (sqBox M) := measurableSet_Icc.prod measurableSet_Icc
  have hvol : (volume : Measure Vec2).real (sqBox M) = (2 * M) ^ 2 := sqBox_real_volume M hM0.le
  have hfin : volume (sqBox M) ≠ ⊤ := sqBox_measure_ne_top M
  have hI : ∫ u in sqBox M, ((ballCount X u ρ : ℝ) - muPlane C ρ) ^ 2 ≤
      ∫ u in sqBox M, (4 * ((ballCount X u R0 : ℝ) - muPlane C R0) ^ 2 + 6 * muPlane C R0 ^ 2) :=
    setIntegral_mono_on hint1 ((hint2.const_mul 4).add (integrableOn_const hfin)) hbox hpt
  rw [integral_add (hint2.const_mul 4) (integrableOn_const hfin), MeasureTheory.integral_const_mul,
      setIntegral_const, hvol, smul_eq_mul] at hI
  unfold boxSpatialVar
  change (1 / (2 * M) ^ 2) * ∫ u in sqBox M, ((ballCount X u ρ : ℝ) - muPlane C ρ) ^ 2 ≤
      4 * ((1 / (2 * M) ^ 2) * ∫ u in sqBox M, ((ballCount X u R0 : ℝ) - muPlane C R0) ^ 2) +
        6 * muPlane C R0 ^ 2
  have hM2 : 0 < (2 * M) ^ 2 := by positivity
  set Iρ := ∫ u in sqBox M, ((ballCount X u ρ : ℝ) - muPlane C ρ) ^ 2
  set I0 := ∫ u in sqBox M, ((ballCount X u R0 : ℝ) - muPlane C R0) ^ 2
  have hmul := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 1 / (2 * M) ^ 2)
  have heq : 1 / (2 * M) ^ 2 * (4 * I0 + (2 * M) ^ 2 * (6 * muPlane C R0 ^ 2)) =
      4 * (1 / (2 * M) ^ 2 * I0) + 6 * muPlane C R0 ^ 2 := by field_simp
  linarith

/-- **Shift-uniform linear Kendall bound** across all horizontal shifts `s ∈ ℝ²`, all radii `ρ ≥ 0`,
and all box half-sides `M ≥ max T₁ T₂`. -/
theorem shifted_crystal_bound_lin (C : CrystalLaminateData) :
    ∃ Cl : ℝ, 0 < Cl ∧ ∃ Cc : ℝ, 0 ≤ Cc ∧
      ∀ s : Vec2, ∀ ρ, 0 ≤ ρ → ∀ M, C.T₁ ≤ M → C.T₂ ≤ M →
        boxSpatialVar (latticeSet (shiftBasis C.bs s) C.T₁ C.T₂) M ρ (muPlane C ρ) ≤
          Cl * ρ + Cc := by
  have hk_nn : 0 ≤ kendallC C.bs.card C.T₁ C.T₂ := by
    unfold kendallC
    have hT₁ := C.hT₁; have hT₂ := C.hT₂
    have hts : 0 ≤ ∑' n : Fin 2 → ℤ, ‖n‖ ^ (-3 : ℝ) := tsum_nonneg (fun _ => by positivity)
    positivity
  set Cl : ℝ := 4 * kendallC C.bs.card C.T₁ C.T₂ + 1
  set Cc : ℝ := 4 * Cl + 6 * muPlane C 1 ^ 2
  refine ⟨Cl, by positivity, Cc, by positivity, fun s ρ hρ M hM1 hM2 => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le C.hT₁ hM1
  have hkend : ∀ r : ℝ, 0 < r →
      boxSpatialVar (latticeSet (shiftBasis C.bs s) C.T₁ C.T₂) M r (muPlane C r) ≤
        4 * (kendallC C.bs.card C.T₁ C.T₂ * r) := by
    intro r hr
    have h := crystal_boxVar C.hT₁ C.hT₂ hr (shiftBasis_latInj C.hinj s) hM1 hM2
    rw [shiftBasis_card, ← muPlane_eq_crystal C r] at h
    exact h
  rcases le_or_gt 1 ρ with hbig | hsmall
  · have h1 := hkend ρ (by linarith)
    nlinarith [show 0 ≤ Cc by positivity]
  · have h1 := small_radius_cmp_crystal C s hρ hsmall.le hM0
    have h2 := hkend 1 one_pos
    have h3 : 0 ≤ Cl * ρ := by positivity
    nlinarith

/-! ### 4. The 3D laminate point set `lam3D C` and global injectivity -/

/-- Index of an individual horizontal crystal plane: block index `n : ℤ` and internal plane slot `r`. -/
abbrev PlaneKey (C : CrystalLaminateData) := (n : ℤ) × Fin (C.blk.offs (blkG n)).length

def planeHeight (C : CrystalLaminateData) (p : PlaneKey C) : ℝ :=
  YG C.blk p.1 + (C.blk.offs (blkG p.1))[p.2]

def planeShift (C : CrystalLaminateData) (p : PlaneKey C) : Vec2 :=
  C.shifts (blkG p.1) p.2

def sitePos3 (C : CrystalLaminateData) (q : PlaneKey C × (ℝ × ℝ) × ℤ × ℤ) : Vec3 :=
  let s := planeShift C q.1
  (planeHeight C q.1, (s.1 + q.2.1.1 + q.2.2.1 * C.T₁, s.2 + q.2.1.2 + q.2.2.2 * C.T₂))

/-- The 3D laminate point set generated by `C`. -/
def lam3D (C : CrystalLaminateData) : Set Vec3 :=
  {w | ∃ (p : PlaneKey C), ∃ b ∈ C.bs, ∃ m₁ m₂ : ℤ, w = sitePos3 C (p, b, m₁, m₂)}

lemma planeHeight_bounds (C : CrystalLaminateData) (p : PlaneKey C) :
    YG C.blk p.1 ≤ planeHeight C p ∧ planeHeight C p < YG C.blk (p.1 + 1) := by
  have hmem : (C.blk.offs (blkG p.1))[p.2] ∈ C.blk.offs (blkG p.1) := List.getElem_mem _
  have hb := C.blk.hoffs (blkG p.1) _ hmem
  unfold planeHeight
  rw [YG_succ]
  have hlt : (C.blk.offs (blkG p.1))[p.2] < ellG C.blk (blkG p.1) := by unfold ellG; exact hb.2
  exact ⟨by linarith [hb.1], by linarith⟩

lemma sitePos3_injOn (C : CrystalLaminateData) :
    Set.InjOn (sitePos3 C) {q : PlaneKey C × (ℝ × ℝ) × ℤ × ℤ | q.2.1 ∈ C.bs} := by
  rintro ⟨⟨n₁, r₁⟩, b₁, m₁, m₂⟩ hb₁ ⟨⟨n₂, r₂⟩, b₂, m₁', m₂'⟩ hb₂ heq
  simp only [Set.mem_ofPred_eq] at hb₁ hb₂
  simp only [sitePos3, Prod.mk.injEq] at heq
  obtain ⟨hht, hxy⟩ := heq
  have hn : n₁ = n₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (planeHeight_bounds C ⟨n₁, r₁⟩).2
      have h2 := (planeHeight_bounds C ⟨n₂, r₂⟩).1
      have h3 := (YG_strictMono C.blk).monotone (show n₁ + 1 ≤ n₂ by omega)
      linarith
    · have h1 := (planeHeight_bounds C ⟨n₂, r₂⟩).2
      have h2 := (planeHeight_bounds C ⟨n₁, r₁⟩).1
      have h3 := (YG_strictMono C.blk).monotone (show n₂ + 1 ≤ n₁ by omega)
      linarith
  subst hn
  have hτ : (C.blk.offs (blkG n₁))[r₁] = (C.blk.offs (blkG n₁))[r₂] := by
    unfold planeHeight at hht; linarith
  have hxy' : (((C.shifts (blkG n₁) r₁).1 + b₁.1 + m₁ * C.T₁,
      (C.shifts (blkG n₁) r₁).2 + b₁.2 + m₂ * C.T₂) : Vec2) =
      ((C.shifts (blkG n₁) r₂).1 + b₂.1 + m₁' * C.T₁,
      (C.shifts (blkG n₁) r₂).2 + b₂.2 + m₂' * C.T₂) :=
    Prod.ext hxy.1 hxy.2
  obtain ⟨hr, hb, hm1, hm2⟩ := C.hdisj (blkG n₁) r₁ r₂ b₁ hb₁ b₂ hb₂ m₁ m₂ m₁' m₂' hτ hxy'
  subst hr; subst hb; subst hm1; subst hm2; rfl

/-! ### 5. Finite-box ball count, integrability, and plane-slice splitting -/

/-- All planes belonging to blocks `n ∈ [-B, B]`. -/
def planeBox (C : CrystalLaminateData) (B : ℕ) : Finset (PlaneKey C) :=
  (Finset.Icc (-(B : ℤ)) B).sigma (fun _ => Finset.univ)

/-- Uniform upper bound on horizontal shift magnitudes across both block types. -/
def maxShift (C : CrystalLaminateData) : ℝ :=
  ∑ x : Bool, ∑ r : Fin (C.blk.offs x).length, (|(C.shifts x r).1| + |(C.shifts x r).2|)

lemma shift_le_maxShift (C : CrystalLaminateData) (p : PlaneKey C) :
    |(planeShift C p).1| ≤ maxShift C ∧ |(planeShift C p).2| ≤ maxShift C := by
  have hinner : |(C.shifts (blkG p.1) p.2).1| + |(C.shifts (blkG p.1) p.2).2| ≤
      ∑ r : Fin (C.blk.offs (blkG p.1)).length,
        (|(C.shifts (blkG p.1) r).1| + |(C.shifts (blkG p.1) r).2|) :=
    Finset.single_le_sum (f := fun r : Fin (C.blk.offs (blkG p.1)).length =>
        |(C.shifts (blkG p.1) r).1| + |(C.shifts (blkG p.1) r).2|)
      (fun _ _ => by positivity) (Finset.mem_univ p.2)
  have houter : (∑ r : Fin (C.blk.offs (blkG p.1)).length,
        (|(C.shifts (blkG p.1) r).1| + |(C.shifts (blkG p.1) r).2|)) ≤ maxShift C :=
    Finset.single_le_sum (f := fun x : Bool => ∑ r : Fin (C.blk.offs x).length,
        (|(C.shifts x r).1| + |(C.shifts x r).2|))
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_univ (blkG p.1))
  unfold planeShift
  exact ⟨by linarith [abs_nonneg (C.shifts (blkG p.1) p.2).2],
         by linarith [abs_nonneg (C.shifts (blkG p.1) p.2).1]⟩

/-- Uniform upper bound on crystal basis magnitudes. -/
def maxBasis (C : CrystalLaminateData) : ℝ :=
  ∑ b ∈ C.bs, (|b.1| + |b.2|)

lemma basis_le_maxBasis (C : CrystalLaminateData) {b : ℝ × ℝ} (hb : b ∈ C.bs) :
    |b.1| ≤ maxBasis C ∧ |b.2| ≤ maxBasis C := by
  have hle := Finset.single_le_sum (f := fun b' : ℝ × ℝ => |b'.1| + |b'.2|)
    (fun _ _ => by positivity) hb
  unfold maxBasis
  exact ⟨by linarith [abs_nonneg b.2], by linarith [abs_nonneg b.1]⟩

lemma horiz_index_bound (C : CrystalLaminateData) {M R : ℝ} (hR : 0 ≤ R)
    {p : PlaneKey C} {b : ℝ × ℝ} (hb : b ∈ C.bs) {m₁ m₂ : ℤ} {u : Vec2}
    (hu1 : |u.1| ≤ M) (hu2 : |u.2| ≤ M)
    (hd : distSq ((planeShift C p).1 + b.1 + m₁ * C.T₁, (planeShift C p).2 + b.2 + m₂ * C.T₂) u ≤ R ^ 2)
    {K2 : ℕ}
    (hK1 : R + M + maxShift C + maxBasis C ≤ (K2 : ℝ) * C.T₁)
    (hK2 : R + M + maxShift C + maxBasis C ≤ (K2 : ℝ) * C.T₂) :
    -(K2 : ℤ) ≤ m₁ ∧ m₁ ≤ K2 ∧ -(K2 : ℤ) ≤ m₂ ∧ m₂ ≤ K2 := by
  unfold distSq normSq dot vsub at hd; simp only at hd
  have hsq1 : ((planeShift C p).1 + b.1 + m₁ * C.T₁ - u.1) ^ 2 ≤ R ^ 2 := by
    nlinarith [sq_nonneg ((planeShift C p).2 + b.2 + m₂ * C.T₂ - u.2)]
  have hsq2 : ((planeShift C p).2 + b.2 + m₂ * C.T₂ - u.2) ^ 2 ≤ R ^ 2 := by
    nlinarith [sq_nonneg ((planeShift C p).1 + b.1 + m₁ * C.T₁ - u.1)]
  have hab1 : |(planeShift C p).1 + b.1 + m₁ * C.T₁ - u.1| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]; exact Real.sqrt_le_sqrt hsq1
  have hab2 : |(planeShift C p).2 + b.2 + m₂ * C.T₂ - u.2| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]; exact Real.sqrt_le_sqrt hsq2
  have hs := shift_le_maxShift C p
  have hbb := basis_le_maxBasis C hb
  have hm1T : |(m₁ : ℝ)| * C.T₁ ≤ (K2 : ℝ) * C.T₁ := by
    have h1 := abs_le.mp hab1
    have h2 := abs_le.mp hu1
    have h3 := abs_le.mp hs.1
    have h4 := abs_le.mp hbb.1
    have h5 : |(m₁ : ℝ) * C.T₁| ≤ R + M + maxShift C + maxBasis C :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(m₁ : ℝ)| * C.T₁ = |(m₁ : ℝ) * C.T₁| := by rw [abs_mul, abs_of_pos C.hT₁]
      _ ≤ R + M + maxShift C + maxBasis C := h5
      _ ≤ (K2 : ℝ) * C.T₁ := hK1
  have hm2T : |(m₂ : ℝ)| * C.T₂ ≤ (K2 : ℝ) * C.T₂ := by
    have h1 := abs_le.mp hab2
    have h2 := abs_le.mp hu2
    have h3 := abs_le.mp hs.2
    have h4 := abs_le.mp hbb.2
    have h5 : |(m₂ : ℝ) * C.T₂| ≤ R + M + maxShift C + maxBasis C :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(m₂ : ℝ)| * C.T₂ = |(m₂ : ℝ) * C.T₂| := by rw [abs_mul, abs_of_pos C.hT₂]
      _ ≤ R + M + maxShift C + maxBasis C := h5
      _ ≤ (K2 : ℝ) * C.T₂ := hK2
  have hm1 : |(m₁ : ℝ)| ≤ K2 := le_of_mul_le_mul_right hm1T C.hT₁
  have hm2 : |(m₂ : ℝ)| ≤ K2 := le_of_mul_le_mul_right hm2T C.hT₂
  have hm1z : |m₁| ≤ (K2 : ℤ) := by exact_mod_cast hm1
  have hm2z : |m₂| ≤ (K2 : ℤ) := by exact_mod_cast hm2
  exact ⟨(abs_le.mp hm1z).1, (abs_le.mp hm1z).2, (abs_le.mp hm2z).1, (abs_le.mp hm2z).2⟩

lemma vert_index_bound (C : CrystalLaminateData) {M R y : ℝ} (hR : 0 ≤ R) (hy : |y| ≤ M)
    {p : PlaneKey C} (hd : (planeHeight C p - y) ^ 2 ≤ R ^ 2)
    {B : ℕ} (hB : M + R + ellMax C.blk ≤ (B : ℝ) * ellMin C.blk) :
    -(B : ℤ) ≤ p.1 ∧ p.1 ≤ B := by
  have hab : |planeHeight C p - y| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]; exact Real.sqrt_le_sqrt hd
  have hmem : (C.blk.offs (blkG p.1))[p.2] ∈ C.blk.offs (blkG p.1) := List.getElem_mem _
  have hτ := C.blk.hoffs (blkG p.1) _ hmem
  have hτ_le : (C.blk.offs (blkG p.1))[p.2] ≤ ellMax C.blk :=
    le_trans (le_of_lt (by unfold ellG; exact hτ.2)) (ellG_le_ellMax C.blk (blkG p.1))
  have hYabs : |YG C.blk p.1| ≤ M + R + ellMax C.blk := by
    have h1 := abs_le.mp hab
    have h2 := abs_le.mp hy
    unfold planeHeight at h1
    exact abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.1]⟩
  have hge := abs_YG_ge C.blk p.1
  have hle : (|p.1| : ℝ) * ellMin C.blk ≤ (B : ℝ) * ellMin C.blk := by linarith
  have hreal : (|p.1| : ℝ) ≤ (B : ℝ) := le_of_mul_le_mul_right hle (ellMin_pos C.blk)
  have hint : |p.1| ≤ (B : ℤ) := by exact_mod_cast hreal
  exact abs_le.mp hint

/-- Choose a horizontal lattice truncation `K2` for `(M, R)`. -/
def horizBoxK (C : CrystalLaminateData) (M R : ℝ) : ℕ :=
  ⌈(R + M + maxShift C + maxBasis C) / C.T₁⌉₊ + ⌈(R + M + maxShift C + maxBasis C) / C.T₂⌉₊

lemma horizBoxK_spec (C : CrystalLaminateData) (M R : ℝ) :
    R + M + maxShift C + maxBasis C ≤ (horizBoxK C M R : ℝ) * C.T₁ ∧
    R + M + maxShift C + maxBasis C ≤ (horizBoxK C M R : ℝ) * C.T₂ := by
  set S := R + M + maxShift C + maxBasis C
  have h1 : S ≤ (horizBoxK C M R : ℝ) * C.T₁ := by
    have hc := Nat.le_ceil (S / C.T₁)
    rw [div_le_iff₀ C.hT₁] at hc
    have hle : (⌈S / C.T₁⌉₊ : ℝ) ≤ (horizBoxK C M R : ℝ) := by
      unfold horizBoxK; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) ⌈S / C.T₂⌉₊]
    nlinarith [C.hT₁]
  have h2 : S ≤ (horizBoxK C M R : ℝ) * C.T₂ := by
    have hc := Nat.le_ceil (S / C.T₂)
    rw [div_le_iff₀ C.hT₂] at hc
    have hle : (⌈S / C.T₂⌉₊ : ℝ) ≤ (horizBoxK C M R : ℝ) := by
      unfold horizBoxK; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) ⌈S / C.T₁⌉₊]
    nlinarith [C.hT₂]
  exact ⟨h1, h2⟩

/-- **Ball count as a finite sum of indicators** on `box3 M`. -/
theorem ballCount3_eq_sum (C : CrystalLaminateData) (M R : ℝ) (hR : 0 ≤ R)
    (B : ℕ) (hB : M + R + ellMax C.blk ≤ (B : ℝ) * ellMin C.blk)
    (K2 : ℕ)
    (hK1 : R + M + maxShift C + maxBasis C ≤ (K2 : ℝ) * C.T₁)
    (hK2 : R + M + maxShift C + maxBasis C ≤ (K2 : ℝ) * C.T₂)
    (z : Vec3) (hz : z ∈ box3 M) :
    (ballCount3 (lam3D C) z R : ℝ) =
      ∑ p ∈ planeBox C B, ∑ b ∈ C.bs, ∑ m₁ ∈ Finset.Icc (-(K2 : ℤ)) K2,
        ∑ m₂ ∈ Finset.Icc (-(K2 : ℤ)) K2,
          if dist3Sq (sitePos3 C (p, b, m₁, m₂)) z ≤ R ^ 2 then (1 : ℝ) else 0 := by
  classical
  obtain ⟨⟨hy1, hy2⟩, ⟨⟨hu1, hu2⟩, ⟨hu3, hu4⟩⟩⟩ := hz
  set I2 := Finset.Icc (-(K2 : ℤ)) K2
  set Dom := planeBox C B ×ˢ C.bs ×ˢ I2 ×ˢ I2
  set T := Dom.filter (fun q => dist3Sq (sitePos3 C q) z ≤ R ^ 2)
  have hset : lam3D C ∩ {w | dist3Sq w z ≤ R ^ 2} = sitePos3 C '' (T : Set _) := by
    ext w
    simp only [lam3D, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter,
      Finset.mem_product, planeBox, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_univ, and_true,
      Dom, T, I2]
    constructor
    · rintro ⟨⟨p, b, hb, m₁, m₂, rfl⟩, hd⟩
      have hv : (planeHeight C p - z.1) ^ 2 ≤ R ^ 2 := by
        unfold dist3Sq sitePos3 at hd; dsimp only at hd
        linarith [distSq_nonneg ((planeShift C p).1 + b.1 + m₁ * C.T₁,
          (planeShift C p).2 + b.2 + m₂ * C.T₂) z.2]
      have hh : distSq ((planeShift C p).1 + b.1 + m₁ * C.T₁,
          (planeShift C p).2 + b.2 + m₂ * C.T₂) z.2 ≤ R ^ 2 := by
        unfold dist3Sq sitePos3 at hd; dsimp only at hd
        linarith [sq_nonneg (planeHeight C p - z.1)]
      have hvn := vert_index_bound C hR (abs_le.mpr ⟨hy1, hy2⟩) hv hB
      have hhm := horiz_index_bound C hR hb (abs_le.mpr ⟨hu1, hu2⟩) (abs_le.mpr ⟨hu3, hu4⟩) hh hK1 hK2
      exact ⟨(p, b, m₁, m₂), ⟨⟨hvn, hb, ⟨hhm.1, hhm.2.1⟩, ⟨hhm.2.2.1, hhm.2.2.2⟩⟩, hd⟩, rfl⟩
    · rintro ⟨⟨p, b, m₁, m₂⟩, ⟨⟨_, hb, _, _⟩, hd⟩, rfl⟩
      exact ⟨⟨p, b, hb, m₁, m₂, rfl⟩, hd⟩
  have hinjT : Set.InjOn (sitePos3 C) (T : Set _) :=
    (sitePos3_injOn C).mono (fun q hq => by
      simp only [T, Dom, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hq
      exact hq.1.2.1)
  unfold ballCount3
  rw [hset, hinjT.ncard_image, Set.ncard_coe_finset]
  simp only [T, Dom]
  rw [Finset.card_filter, Nat.cast_sum]
  simp_rw [Finset.sum_product]
  push_cast
  rfl

lemma measurable_ind3 (p : Vec3) (R : ℝ) :
    Measurable (fun z : Vec3 => if dist3Sq p z ≤ R ^ 2 then (1 : ℝ) else 0) := by
  have hc : Continuous (fun z : Vec3 => dist3Sq p z) := by
    unfold dist3Sq distSq normSq dot vsub; fun_prop
  exact Measurable.ite (isClosed_le hc continuous_const).measurableSet measurable_const measurable_const

/-- `(ballCount3 (lam3D C) z R - c)²` is integrable on `box3 M`. -/
theorem integrableOn_ballCount3 (C : CrystalLaminateData) (M R c : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun z => ((ballCount3 (lam3D C) z R : ℝ) - c) ^ 2) (box3 M) := by
  set B := ⌈(M + R + ellMax C.blk) / ellMin C.blk⌉₊
  have hB : M + R + ellMax C.blk ≤ (B : ℝ) * ellMin C.blk := by
    have := Nat.le_ceil ((M + R + ellMax C.blk) / ellMin C.blk)
    rwa [div_le_iff₀ (ellMin_pos C.blk)] at this
  set K2 := horizBoxK C M R
  obtain ⟨hK1, hK2⟩ := horizBoxK_spec C M R
  set I2 := Finset.Icc (-(K2 : ℤ)) K2
  set Sfun : Vec3 → ℝ := fun z =>
    ∑ p ∈ planeBox C B, ∑ b ∈ C.bs, ∑ m₁ ∈ I2, ∑ m₂ ∈ I2,
      if dist3Sq (sitePos3 C (p, b, m₁, m₂)) z ≤ R ^ 2 then (1 : ℝ) else 0
  set g : Vec3 → ℝ := fun z => (Sfun z - c) ^ 2
  have hSm : Measurable Sfun :=
    Finset.measurable_sum _ (fun p _ => Finset.measurable_sum _ (fun b _ =>
      Finset.measurable_sum _ (fun m₁ _ => Finset.measurable_sum _ (fun m₂ _ =>
        measurable_ind3 _ R))))
  have hgm : Measurable g := (hSm.sub measurable_const).pow_const 2
  set Nm : ℝ := (planeBox C B).card * C.bs.card * I2.card * I2.card
  have hgb : ∀ z, ‖g z‖ ≤ (Nm + |c|) ^ 2 := by
    intro z
    have h0 : 0 ≤ Sfun z := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))))
    have h1 : Sfun z ≤ Nm := by
      calc Sfun z ≤ ∑ _p ∈ planeBox C B, ∑ _b ∈ C.bs, ∑ _m₁ ∈ I2, ∑ _m₂ ∈ I2, (1 : ℝ) :=
            Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ =>
              Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num))))
        _ = Nm := by simp [Nm]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |Sfun z - c| ≤ Nm + |c| := by
      have := abs_sub (Sfun z) c; rw [abs_of_nonneg h0] at this; linarith
    have := abs_le.mp habs
    nlinarith
  have hmeas : MeasurableSet (box3 M) :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hfin : volume (box3 M) < ⊤ := by
    unfold box3 sqBox
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    simp only [Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hgi : IntegrableOn g (box3 M) :=
    IntegrableOn.of_bound hfin hgm.aestronglyMeasurable ((Nm + |c|) ^ 2) (ae_of_all _ hgb)
  exact hgi.congr_fun (fun z hz => by simp only [g, Sfun, I2, ballCount3_eq_sum C M R hR B hB K2 hK1 hK2 z hz]) hmeas

lemma integrableOn_slice (C : CrystalLaminateData) (M R c y : ℝ) (hR : 0 ≤ R) (hy : |y| ≤ M) :
    IntegrableOn (fun u : Vec2 => ((ballCount3 (lam3D C) (y, u) R : ℝ) - c) ^ 2) (sqBox M) := by
  set B := ⌈(M + R + ellMax C.blk) / ellMin C.blk⌉₊
  have hB : M + R + ellMax C.blk ≤ (B : ℝ) * ellMin C.blk := by
    have := Nat.le_ceil ((M + R + ellMax C.blk) / ellMin C.blk)
    rwa [div_le_iff₀ (ellMin_pos C.blk)] at this
  set K2 := horizBoxK C M R
  obtain ⟨hK1, hK2⟩ := horizBoxK_spec C M R
  set I2 := Finset.Icc (-(K2 : ℤ)) K2
  set Sfun : Vec2 → ℝ := fun u =>
    ∑ p ∈ planeBox C B, ∑ b ∈ C.bs, ∑ m₁ ∈ I2, ∑ m₂ ∈ I2,
      if dist3Sq (sitePos3 C (p, b, m₁, m₂)) (y, u) ≤ R ^ 2 then (1 : ℝ) else 0
  set g : Vec2 → ℝ := fun u => (Sfun u - c) ^ 2
  have hSm : Measurable Sfun :=
    Finset.measurable_sum _ (fun p _ => Finset.measurable_sum _ (fun b _ =>
      Finset.measurable_sum _ (fun m₁ _ => Finset.measurable_sum _ (fun m₂ _ =>
        (measurable_ind3 _ R).comp (measurable_const.prodMk measurable_id)))))
  have hgm : Measurable g := (hSm.sub measurable_const).pow_const 2
  set Nm : ℝ := (planeBox C B).card * C.bs.card * I2.card * I2.card
  have hgb : ∀ u, ‖g u‖ ≤ (Nm + |c|) ^ 2 := by
    intro u
    have h0 : 0 ≤ Sfun u := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))))
    have h1 : Sfun u ≤ Nm := by
      calc Sfun u ≤ ∑ _p ∈ planeBox C B, ∑ _b ∈ C.bs, ∑ _m₁ ∈ I2, ∑ _m₂ ∈ I2, (1 : ℝ) :=
            Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ =>
              Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num))))
        _ = Nm := by simp [Nm]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |Sfun u - c| ≤ Nm + |c| := by
      have := abs_sub (Sfun u) c; rw [abs_of_nonneg h0] at this; linarith
    have := abs_le.mp habs
    nlinarith
  have hmeas : MeasurableSet (sqBox M) := measurableSet_Icc.prod measurableSet_Icc
  have hfin : volume (sqBox M) < ⊤ := lt_top_iff_ne_top.mpr (sqBox_measure_ne_top M)
  have hgi : IntegrableOn g (sqBox M) :=
    IntegrableOn.of_bound hfin hgm.aestronglyMeasurable ((Nm + |c|) ^ 2) (ae_of_all _ hgb)
  refine hgi.congr_fun (fun u hu => ?_) hmeas
  have hz : ((y, u) : Vec3) ∈ box3 M := ⟨abs_le.mp hy, hu⟩
  simp only [g, Sfun, I2, ballCount3_eq_sum C M R hR B hB K2 hK1 hK2 (y, u) hz]

/-- Radius of the slice of the 3D ball `B((y, u), R)` by plane `p`. -/
def rhoP (C : CrystalLaminateData) (R y : ℝ) (p : PlaneKey C) : ℝ :=
  Real.sqrt (R ^ 2 - (planeHeight C p - y) ^ 2)

/-- In-plane disk count of a shifted crystal as a finite sum over `(b, m₁, m₂)`. -/
lemma plane_ballCount_eq_sum (C : CrystalLaminateData) (p : PlaneKey C) (M R ρ : ℝ)
    (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) (K2 : ℕ)
    (hK1 : R + M + maxShift C + maxBasis C ≤ (K2 : ℝ) * C.T₁)
    (hK2 : R + M + maxShift C + maxBasis C ≤ (K2 : ℝ) * C.T₂)
    (u : Vec2) (hu1 : |u.1| ≤ M) (hu2 : |u.2| ≤ M) :
    (ballCount (latticeSet (shiftBasis C.bs (planeShift C p)) C.T₁ C.T₂) u ρ : ℝ) =
      ∑ b ∈ C.bs, ∑ m₁ ∈ Finset.Icc (-(K2 : ℤ)) K2, ∑ m₂ ∈ Finset.Icc (-(K2 : ℤ)) K2,
        if distSq ((planeShift C p).1 + b.1 + m₁ * C.T₁, (planeShift C p).2 + b.2 + m₂ * C.T₂) u ≤ ρ ^ 2
        then (1 : ℝ) else 0 := by
  classical
  set s := planeShift C p
  set I2 := Finset.Icc (-(K2 : ℤ)) K2
  set Dom := C.bs ×ˢ I2 ×ˢ I2
  set f : (ℝ × ℝ) × ℤ × ℤ → Vec2 := fun q => (s.1 + q.1.1 + q.2.1 * C.T₁, s.2 + q.1.2 + q.2.2 * C.T₂)
  set T := Dom.filter (fun q => distSq (f q) u ≤ ρ ^ 2)
  have hR : 0 ≤ R := le_trans hρ hρR
  have hset : ballSet (latticeSet (shiftBasis C.bs s) C.T₁ C.T₂) u ρ = f '' (T : Set _) := by
    ext w
    simp only [ballSet, closedDisk, latticeSet, shiftBasis, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_image, Finset.mem_image, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc,
      Dom, T, I2]
    constructor
    · rintro ⟨⟨b', ⟨b, hb, rfl⟩, m₁, m₂, rfl⟩, hd⟩
      have heq : (b.1 + s.1 + m₁ * C.T₁, b.2 + s.2 + m₂ * C.T₂) = f (b, m₁, m₂) :=
        Prod.ext (by simp only [f]; ring) (by simp only [f]; ring)
      rw [heq] at hd
      have hdR : distSq (f (b, m₁, m₂)) u ≤ R ^ 2 := le_trans hd (by nlinarith)
      have hhm := horiz_index_bound C hR hb hu1 hu2 hdR hK1 hK2
      exact ⟨(b, m₁, m₂), ⟨⟨hb, ⟨hhm.1, hhm.2.1⟩, ⟨hhm.2.2.1, hhm.2.2.2⟩⟩, hd⟩, heq.symm⟩
    · rintro ⟨⟨b, m₁, m₂⟩, ⟨⟨hb, _, _⟩, hd⟩, rfl⟩
      refine ⟨⟨(b.1 + s.1, b.2 + s.2), ⟨b, hb, rfl⟩, m₁, m₂, ?_⟩, hd⟩
      exact Prod.ext (by simp only [f]; ring) (by simp only [f]; ring)
  have hinjT : Set.InjOn f (T : Set _) := by
    intro q₁ hq₁ q₂ hq₂ hfq
    simp only [T, Dom, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hq₁ hq₂
    simp only [f, Prod.mk.injEq] at hfq
    have h0 : ((q₁.1.1 + q₁.2.1 * C.T₁, q₁.1.2 + q₁.2.2 * C.T₂) : ℝ × ℝ) =
        (q₂.1.1 + q₂.2.1 * C.T₁, q₂.1.2 + q₂.2.2 * C.T₂) :=
      Prod.ext (by linarith [hfq.1]) (by linarith [hfq.2])
    obtain ⟨hb, hm1, hm2⟩ := C.hinj q₁.1 hq₁.1.1 q₂.1 hq₂.1.1 _ _ _ _ h0
    exact Prod.ext hb (Prod.ext hm1 hm2)
  unfold ballCount
  rw [hset, hinjT.ncard_image, Set.ncard_coe_finset]
  simp only [T, Dom]
  rw [Finset.card_filter, Nat.cast_sum]
  simp_rw [Finset.sum_product]
  push_cast
  rfl

/-- **Ball count equals the sum of in-plane shifted-crystal disk counts.** -/
theorem ballCount3_eq_planes (C : CrystalLaminateData) (M R : ℝ) (hR : 0 ≤ R)
    (B : ℕ) (hB : M + R + ellMax C.blk ≤ (B : ℝ) * ellMin C.blk)
    (z : Vec3) (hz : z ∈ box3 M) :
    (ballCount3 (lam3D C) z R : ℝ) = ∑ p ∈ planeBox C B,
      if (planeHeight C p - z.1) ^ 2 ≤ R ^ 2 then
        (ballCount (latticeSet (shiftBasis C.bs (planeShift C p)) C.T₁ C.T₂) z.2 (rhoP C R z.1 p) : ℝ)
      else 0 := by
  classical
  set K2 := horizBoxK C M R
  obtain ⟨hK1, hK2⟩ := horizBoxK_spec C M R
  rw [ballCount3_eq_sum C M R hR B hB K2 hK1 hK2 z hz]
  obtain ⟨_, ⟨⟨hu1, hu2⟩, ⟨hu3, hu4⟩⟩⟩ := hz
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split_ifs with hp
  · have hρ2 : rhoP C R z.1 p ^ 2 = R ^ 2 - (planeHeight C p - z.1) ^ 2 := by
      unfold rhoP; exact Real.sq_sqrt (by linarith)
    have hρR : rhoP C R z.1 p ≤ R := by
      unfold rhoP
      have := Real.sqrt_le_sqrt
        (show R ^ 2 - (planeHeight C p - z.1) ^ 2 ≤ R ^ 2 by nlinarith [sq_nonneg (planeHeight C p - z.1)])
      rwa [Real.sqrt_sq hR] at this
    rw [plane_ballCount_eq_sum C p M R (rhoP C R z.1 p) (Real.sqrt_nonneg _) hρR K2 hK1 hK2
        z.2 (abs_le.mpr ⟨hu1, hu2⟩) (abs_le.mpr ⟨hu3, hu4⟩), hρ2]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun m₁ _ =>
      Finset.sum_congr rfl (fun m₂ _ => ?_)))
    refine if_congr ?_ rfl rfl
    unfold dist3Sq sitePos3; dsimp only; constructor <;> intro h <;> linarith
  · push Not at hp
    refine Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun m₁ _ =>
      Finset.sum_eq_zero (fun m₂ _ => ?_)))
    rw [ite_eq_right]; intro h
    exfalso; unfold dist3Sq sitePos3 at h; dsimp only at h
    linarith [distSq_nonneg ((planeShift C p).1 + b.1 + m₁ * C.T₁,
      (planeShift C p).2 + b.2 + m₂ * C.T₂) z.2]

/-! ### 6. Active-plane count bound and vertical mean identity -/

def mMax (D : BlockData) : ℕ := max (D.offs false).length (D.offs true).length

def cAct (D : BlockData) (R : ℝ) : ℝ :=
  (mMax D : ℝ) * (2 * (R + ellMax D) / ellMin D + 1)

lemma cAct_nonneg (D : BlockData) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ cAct D R := by
  unfold cAct
  have h1 := ellMin_pos D; have h2 := ellMax_pos D
  positivity

lemma card_active_planes (C : CrystalLaminateData) (B : ℕ) (y R : ℝ) (hR : 0 ≤ R) :
    (((planeBox C B).filter (fun p => (planeHeight C p - y) ^ 2 ≤ R ^ 2)).card : ℝ) ≤
      cAct C.blk R := by
  classical
  set F := (planeBox C B).filter (fun p => (planeHeight C p - y) ^ 2 ≤ R ^ 2)
  set Fn := (Finset.Icc (-(B : ℤ)) B).filter (fun n => |YG C.blk n - y| ≤ R + ellMax C.blk)
  have hsubF : F ⊆ Fn.sigma (fun _ => Finset.univ) := by
    intro p hp
    simp only [F, planeBox, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_univ,
      and_true, Fn] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have hab : |planeHeight C p - y| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]; exact Real.sqrt_le_sqrt hp.2
    have hmem : (C.blk.offs (blkG p.1))[p.2] ∈ C.blk.offs (blkG p.1) := List.getElem_mem _
    have hτ := C.blk.hoffs (blkG p.1) _ hmem
    have hτ_le : (C.blk.offs (blkG p.1))[p.2] ≤ ellMax C.blk :=
      le_trans (le_of_lt (by unfold ellG; exact hτ.2)) (ellG_le_ellMax C.blk (blkG p.1))
    have h1 := abs_le.mp hab
    unfold planeHeight at h1
    exact abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.1]⟩
  have hF_le_Fn : (F.card : ℝ) ≤ (mMax C.blk : ℝ) * (Fn.card : ℝ) := by
    have h1 : F.card ≤ (Fn.sigma (fun _ => (Finset.univ : Finset (Fin (C.blk.offs (blkG _)).length)))).card :=
      Finset.card_le_card hsubF
    rw [Finset.card_sigma] at h1
    have h2 : ∑ n ∈ Fn, (Finset.univ : Finset (Fin (C.blk.offs (blkG n)).length)).card ≤
        ∑ _n ∈ Fn, mMax C.blk := by
      refine Finset.sum_le_sum (fun n _ => ?_)
      simp only [Finset.card_univ, Fintype.card_fin]
      cases blkG n
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h2
    exact_mod_cast le_trans h1 h2
  have hFn_le : (Fn.card : ℝ) ≤ 2 * (R + ellMax C.blk) / ellMin C.blk + 1 := by
    rcases Fn.eq_empty_or_nonempty with hE | hNE
    · rw [hE]; simp; have := ellMin_pos C.blk; have := ellMax_pos C.blk; positivity
    set a := Fn.min' hNE
    set W : ℝ := 2 * (R + ellMax C.blk) / ellMin C.blk
    have hW0 : 0 ≤ W := by
      unfold W; have := ellMin_pos C.blk; have := ellMax_pos C.blk; positivity
    have hsub : Fn ⊆ Finset.Icc a (a + ⌊W⌋₊) := by
      intro n hn
      have ha : a ≤ n := Fn.min'_le n hn
      have h1 := YG_sub_ge C.blk ha
      have h2 := abs_le.mp (Finset.mem_filter.mp hn).2
      have h3 := abs_le.mp (Finset.mem_filter.mp (Fn.min'_mem hNE)).2
      have h4 : ((n - a : ℤ) : ℝ) * ellMin C.blk ≤ 2 * (R + ellMax C.blk) := by linarith
      have h5 : ((n - a : ℤ) : ℝ) ≤ W := (le_div_iff₀ (ellMin_pos C.blk)).mpr h4
      have h6 : ((n - a : ℤ) : ℝ) < (⌊W⌋₊ : ℝ) + 1 := lt_of_le_of_lt h5 (Nat.lt_floor_add_one W)
      have h7 : n - a < (⌊W⌋₊ : ℤ) + 1 := by exact_mod_cast h6
      simp only [Finset.mem_Icc]; constructor <;> omega
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc, show a + (⌊W⌋₊ : ℤ) + 1 - a = (⌊W⌋₊ : ℤ) + 1 by ring] at hcard
    have hnat : Fn.card ≤ ⌊W⌋₊ + 1 := by omega
    have hreal : (Fn.card : ℝ) ≤ (⌊W⌋₊ : ℝ) + 1 := by exact_mod_cast hnat
    linarith [Nat.floor_le hW0]
  unfold cAct
  exact le_trans hF_le_Fn (mul_le_mul_of_nonneg_left hFn_le (Nat.cast_nonneg _))

lemma fin_sum_eq_list_map_sum (l : List ℝ) (f : ℝ → ℝ) :
    (∑ r : Fin l.length, f l[r]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t _ =>
    simp [Fin.sum_univ_succ]

lemma muPlane_sum_eq (C : CrystalLaminateData) (R y : ℝ) (B : ℕ) :
    ∑ p ∈ (planeBox C B).filter (fun p => (planeHeight C p - y) ^ 2 ≤ R ^ 2),
        muPlane C (rhoP C R y p) =
      kapPlane C * SvertG C.blk R B y := by
  unfold SvertG blockGz planeBox
  rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [← fin_sum_eq_list_map_sum (C.blk.offs (blkG n)) (fun τ => Gz R (YG C.blk n + τ - y)),
      Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs with h
  · unfold planeHeight at h
    unfold muPlane rhoP Gz planeHeight
    rw [Real.sq_sqrt (by linarith), max_eq_left (by linarith)]
  · push Not at h
    unfold planeHeight at h
    unfold Gz
    rw [max_eq_right (by linarith)]; ring

/-! ### 7. Horizontal–vertical variance lower bound (Steps C–D) -/

set_option maxHeartbeats 4000000 in
/-- **Inner (in-plane) lower bound at a fixed height `y`.** -/
theorem inner_lower_generic (C : CrystalLaminateData) (M R c y Bh : ℝ)
    (hM : 0 < M) (hR : 0 ≤ R) (hy : |y| ≤ M)
    (B : ℕ) (hB : M + R + ellMax C.blk ≤ (B : ℝ) * ellMin C.blk)
    (hplane : ∀ s : Vec2, ∀ ρ, 0 ≤ ρ → ρ ≤ R →
      boxSpatialVar (latticeSet (shiftBasis C.bs s) C.T₁ C.T₂) M ρ (muPlane C ρ) ≤ Bh) :
    (2 * M) ^ 2 * ((kapPlane C * SvertG C.blk R B y - c) ^ 2 / 2 - (cAct C.blk R) ^ 2 * Bh) ≤
      ∫ u in sqBox M, ((ballCount3 (lam3D C) (y, u) R : ℝ) - c) ^ 2 := by
  classical
  set F := (planeBox C B).filter (fun p => (planeHeight C p - y) ^ 2 ≤ R ^ 2)
  set e : PlaneKey C → Vec2 → ℝ := fun p u =>
    (ballCount (latticeSet (shiftBasis C.bs (planeShift C p)) C.T₁ C.T₂) u (rhoP C R y p) : ℝ) -
      muPlane C (rhoP C R y p)
  set a := kapPlane C * SvertG C.blk R B y - c
  have hmeas : MeasurableSet (sqBox M) := measurableSet_Icc.prod measurableSet_Icc
  have hfin : volume (sqBox M) ≠ ⊤ := sqBox_measure_ne_top M
  have hvol : (volume : Measure Vec2).real (sqBox M) = (2 * M) ^ 2 := sqBox_real_volume M hM.le
  have hρ : ∀ p ∈ F, 0 ≤ rhoP C R y p ∧ rhoP C R y p ≤ R := by
    intro p hp
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    unfold rhoP
    have := Real.sqrt_le_sqrt
      (show R ^ 2 - (planeHeight C p - y) ^ 2 ≤ R ^ 2 by nlinarith [sq_nonneg (planeHeight C p - y)])
    rwa [Real.sqrt_sq hR] at this
  have hBh : 0 ≤ Bh := by
    have h0 := hplane (0, 0) 0 le_rfl hR
    refine le_trans ?_ h0
    unfold boxSpatialVar
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) (fun _ _ => sq_nonneg _))
  have he_int : ∀ p ∈ F, IntegrableOn (fun u => e p u ^ 2) (sqBox M) := fun p hp =>
    integrableOn_crystal_sub_sq C.hT₁ C.hT₂ (hρ p hp).1 (shiftBasis_latInj C.hinj (planeShift C p))
  have he_bd : ∀ p ∈ F, ∫ u in sqBox M, e p u ^ 2 ≤ (2 * M) ^ 2 * Bh := by
    intro p hp
    have h := hplane (planeShift C p) (rhoP C R y p) (hρ p hp).1 (hρ p hp).2
    unfold boxSpatialVar at h
    have hM2 : 0 < (2 * M) ^ 2 := by positivity
    change (1 / (2 * M) ^ 2) * ∫ u in sqBox M, e p u ^ 2 ≤ Bh at h
    have := mul_le_mul_of_nonneg_left h hM2.le
    rw [← mul_assoc, mul_one_div_cancel hM2.ne', one_mul] at this
    exact this
  have hpt : ∀ u ∈ sqBox M, a ^ 2 / 2 - (F.card : ℝ) * ∑ p ∈ F, e p u ^ 2 ≤
      ((ballCount3 (lam3D C) (y, u) R : ℝ) - c) ^ 2 := by
    intro u hu
    have hz : ((y, u) : Vec3) ∈ box3 M := ⟨abs_le.mp hy, hu⟩
    rw [ballCount3_eq_planes C M R hR B hB (y, u) hz]
    simp only
    rw [← Finset.sum_filter]
    have hsplit : ∑ p ∈ F,
        (ballCount (latticeSet (shiftBasis C.bs (planeShift C p)) C.T₁ C.T₂) u (rhoP C R y p) : ℝ) - c =
        a + ∑ p ∈ F, e p u := by
      simp only [a, e, Finset.sum_sub_distrib, ← muPlane_sum_eq C R y B]; ring
    rw [hsplit]
    have hcs := sq_sum_le_card_mul_sum_sq (s := F) (f := fun p => e p u)
    nlinarith [sq_nonneg (a + 2 * ∑ p ∈ F, e p u)]
  have hrhs_int : IntegrableOn (fun u => a ^ 2 / 2 - (F.card : ℝ) * ∑ p ∈ F, e p u ^ 2) (sqBox M) :=
    (integrableOn_const hfin).sub ((integrable_finsetSum F (fun p hp => he_int p hp)).const_mul _)
  have hmono := setIntegral_mono_on hrhs_int (integrableOn_slice C M R c y hR hy) hmeas hpt
  rw [integral_sub (integrableOn_const hfin)
        ((integrable_finsetSum F (fun p hp => he_int p hp)).const_mul _),
      setIntegral_const, hvol, smul_eq_mul, MeasureTheory.integral_const_mul,
      integral_finsetSum F (fun p hp => he_int p hp)] at hmono
  have hsum : ∑ p ∈ F, ∫ u in sqBox M, e p u ^ 2 ≤ (F.card : ℝ) * ((2 * M) ^ 2 * Bh) := by
    calc ∑ p ∈ F, ∫ u in sqBox M, e p u ^ 2 ≤ ∑ _p ∈ F, (2 * M) ^ 2 * Bh := Finset.sum_le_sum he_bd
      _ = _ := by simp
  have hcard := card_active_planes C B y R hR
  have hF0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have hc2 : (F.card : ℝ) * ((F.card : ℝ) * ((2 * M) ^ 2 * Bh)) ≤
      (cAct C.blk R) ^ 2 * ((2 * M) ^ 2 * Bh) := by
    have h0 : 0 ≤ (2 * M) ^ 2 * Bh := by positivity
    have : (F.card : ℝ) * (F.card : ℝ) ≤ (cAct C.blk R) ^ 2 := by
      nlinarith [cAct_nonneg C.blk hR]
    nlinarith
  have : (F.card : ℝ) * ∑ p ∈ F, ∫ u in sqBox M, e p u ^ 2 ≤
      (cAct C.blk R) ^ 2 * ((2 * M) ^ 2 * Bh) :=
    le_trans (mul_le_mul_of_nonneg_left hsum hF0) hc2
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **3D box variance lower bound**: half the vertical mean-square fluctuation minus the
Cauchy–Schwarz in-plane crystal error. -/
theorem boxVar3_lower_generic (C : CrystalLaminateData) (M R c Bh : ℝ)
    (hM : 0 < M) (hR : 0 ≤ R) (B : ℕ) (hB : M + R + ellMax C.blk ≤ (B : ℝ) * ellMin C.blk)
    (hplane : ∀ s : Vec2, ∀ ρ, 0 ≤ ρ → ρ ≤ R →
      boxSpatialVar (latticeSet (shiftBasis C.bs s) C.T₁ C.T₂) M ρ (muPlane C ρ) ≤ Bh) :
    (1 / (2 * M) * ∫ y in (-M)..M, (kapPlane C * SvertG C.blk R B y - c) ^ 2) / 2 -
        (cAct C.blk R) ^ 2 * Bh ≤
      boxVar3 (lam3D C) M R c := by
  have hint := integrableOn_ballCount3 C M R c hR
  unfold boxVar3
  unfold box3 at hint ⊢
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]
  have hinner : IntegrableOn (fun y => ∫ u in sqBox M, ((ballCount3 (lam3D C) (y, u) R : ℝ) - c) ^ 2)
      (Set.Icc (-M) M) := by
    have h1 : Integrable (fun z : Vec3 => ((ballCount3 (lam3D C) z R : ℝ) - c) ^ 2)
        (((volume : Measure ℝ).restrict (Set.Icc (-M) M)).prod ((volume : Measure Vec2).restrict (sqBox M))) := by
      rw [Measure.prod_restrict]; exact hint
    exact h1.integral_prod_left
  set G : ℝ → ℝ := fun y =>
    (2 * M) ^ 2 * ((kapPlane C * SvertG C.blk R B y - c) ^ 2 / 2 - (cAct C.blk R) ^ 2 * Bh)
  have hGc : Continuous G := by
    simp only [G]
    exact continuous_const.mul
      ((((continuous_const.mul (SvertG_continuous C.blk R B)).sub continuous_const).pow 2).div_const 2
        |>.sub continuous_const)
  have hmono := setIntegral_mono_on hGc.integrableOn_Icc hinner measurableSet_Icc
    (fun y hy => inner_lower_generic C M R c y Bh hM hR (abs_le.mpr hy) B hB hplane)
  have hsq : Continuous (fun y => (kapPlane C * SvertG C.blk R B y - c) ^ 2) :=
    ((continuous_const.mul (SvertG_continuous C.blk R B)).sub continuous_const).pow 2
  have eG : ∫ y in Set.Icc (-M) M, G y =
      (2 * M) ^ 2 * ((∫ y in (-M)..M, (kapPlane C * SvertG C.blk R B y - c) ^ 2) / 2 -
        2 * M * ((cAct C.blk R) ^ 2 * Bh)) := by
    simp only [G]
    rw [MeasureTheory.integral_const_mul,
        integral_sub ((hsq.div_const 2).integrableOn_Icc) continuous_const.integrableOn_Icc,
        setIntegral_const, Real.volume_real_Icc_of_le (by linarith), integral_div,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), smul_eq_mul]
    ring
  rw [eG] at hmono
  have hM3 : 0 < (2 * M) ^ 3 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / (2 * M) ^ 3)
  have e2 : 1 / (2 * M) ^ 3 * ((2 * M) ^ 2 *
        ((∫ y in (-M)..M, (kapPlane C * SvertG C.blk R B y - c) ^ 2) / 2 -
          2 * M * ((cAct C.blk R) ^ 2 * Bh))) =
      (1 / (2 * M) * ∫ y in (-M)..M, (kapPlane C * SvertG C.blk R B y - c) ^ 2) / 2 -
        (cAct C.blk R) ^ 2 * Bh := by
    field_simp
  rw [e2] at hmul
  exact hmul

end

end TorquatoStillinger.Generic3D
