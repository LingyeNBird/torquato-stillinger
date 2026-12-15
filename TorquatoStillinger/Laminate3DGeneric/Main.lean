module

public import TorquatoStillinger.Laminate3DGeneric.Model

@[expose] public section

/-!
# Generic 3D Pisot non-hyperuniformity and specialization to the 3D Σ7-twist FCC laminate

This module completes the formalization of Theorem 5.4(3) and Appendix B:

1. **`generic3D_not_hyperuniform`**: For *any* 3D crystal laminate `C : CrystalLaminateData`
   stacked along the two-sided fixed point of `a ↦ a^5 b, b ↦ ab` (arbitrary block heights
   `ℓ_a, ℓ_b > 0`, arbitrary internal plane elevations `0 ≤ τ < ℓ_x` with multiplicity allowed,
   arbitrary per-plane horizontal shifts `s_{x,r} ∈ ℝ²`, and arbitrary 2D rectangular crystal
   `bs + T₁ℤ × T₂ℤ`), whenever the two blocks have distinct linear planar densities
   (`ℓ_a m_b ≠ ℓ_b m_a`), the 3D point set `lam3D C` is **not** deterministically hyperuniform:
   `¬ IsHyperuniform3 (lam3D C)`.
   Along `R_K = 2 L_{a,K} + L_{b,K} / 2 ≍ λ₁^K`, the vertical variance grows as
   `Ω(λ₁^{4K} λ₂^{2K}) = Ω(R_K^{4 + 2β})` (`4 + 2β ≈ 3.6722 > 3`), while the shift-uniform
   Kendall crystal bound caps the total Cauchy–Schwarz in-plane error at `O(R_K^3)`.

2. **`sigma7CSL_latInj`, `sigma7CSL_covolume`**: Explicit rectangular-crystal representation of
   the 2D Σ7 coincidence-site hexagonal lattice `Γ = Σ7` (`T₁ = √7`, `T₂ = √21`, two-point basis
   `{(0, 0), (√7 / 2, √21 / 2)}`, covolume `7√3 / 2`).

3. **`sigma7Twist3D_not_hyperuniform` / `sigma7Twist3D_csl_not_hyperuniform`**: Specialization
   to the 3D Σ7-twist FCC packing with `m_a = 56` (8 layers × 7 orbits), `m_b = 63` (9 layers ×
   7 orbits), and Krawczyk-certified block heights `ℓ_a ∈ [6.82, 6.83]`, `ℓ_b ∈ [7.64, 7.65]`,
   where `ℓ_a m_b - ℓ_b m_a ≥ 1.26 > 0`.
-/

namespace TorquatoStillinger.Generic3D

noncomputable section

open Finset Real

/-! ### 1. Growth rate `λ₁ λ₂² = 12 - 4√5 > 3 > 1` -/

lemma lam1_mul_lam2_sq_gt_three : (3 : ℝ) < lam1 * lam2 ^ 2 := by
  have hs := s5_bounds
  have h5 := s5_sq
  have hprod : lam1 * lam2 = 4 := by unfold lam1 lam2; nlinarith
  have h1 : lam1 * lam2 ^ 2 = 4 * lam2 := by
    rw [sq, ← mul_assoc, hprod]
  rw [h1]; unfold lam2; linarith [hs.2]

lemma pow_unbounded_of_gt_one {q : ℝ} (hq : 1 < q) (A : ℝ) : ∃ K : ℕ, A < q ^ K := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (q - 1) ≤ q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hnn : 0 ≤ (n : ℝ) * (q - 1) := mul_nonneg (Nat.cast_nonneg n) hq1.le
      rw [pow_succ]; push_cast
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max A 0 / (q - 1))
  refine ⟨n, ?_⟩
  have h1 : max A 0 < (n : ℝ) * (q - 1) := (div_lt_iff₀ hq1).mp hn
  have h2 := hbern n
  linarith [le_max_left A 0]

/-! ### 2. Generic 3D non-hyperuniformity theorem (Appendix B) -/

set_option maxHeartbeats 8000000 in
/-- **Generic 3D Pisot non-hyperuniformity (Appendix B / Theorem 5.4(3))**:
for any 3D crystal laminate `C` stacked along the `a ↦ a^5 b, b ↦ ab` fixed point with
`ℓ_a m_b ≠ ℓ_b m_a`, the 3D point set `lam3D C` is not hyperuniform. -/
theorem generic3D_not_hyperuniform (C : CrystalLaminateData)
    (hdet : C.blk.la * m0G C.blk true ≠ C.blk.lb * m0G C.blk false) :
    ¬ IsHyperuniform3 (lam3D C) := by
  rintro ⟨μ, hHU⟩
  set D := C.blk
  obtain ⟨R0, hR0⟩ := hHU 1 one_pos
  obtain ⟨K0, hDK⟩ := DK_asymptotic D hdet
  obtain ⟨Cl, hCl, Cc, hCc, hplane⟩ := shifted_crystal_bound_lin C
  have hkap : 0 < kapPlane C := kapPlane_pos C
  have hClead : C_lead D ≠ 0 := C_lead_ne_zero D hdet
  have hSpos : 0 < D.la + D.lb := add_pos D.hla D.hlb
  have hemin : 0 < ellMin D := ellMin_pos D
  have hemax : 0 < ellMax D := ellMax_pos D
  have hl1 : 0 < lam1 := lam1_pos
  have hl1_gt1 : 1 < lam1 := by linarith [lam1_gt_five]
  -- Vertical growth coefficient and horizontal+hyperuniformity error coefficient
  set cVert : ℝ := kapPlane C ^ 2 * C_lead D ^ 2 / (256 * (D.la + D.lb) ^ 2 * lam1 ^ 3) with hcVert
  have hcVert_pos : 0 < cVert := by
    have hC2 : 0 < C_lead D ^ 2 := sq_pos_of_ne_zero hClead
    positivity
  set Aact : ℝ := (mMax D : ℝ) * (2 * (1 + ellMax D) / ellMin D + 1)
  have hAact_nn : 0 ≤ Aact := by positivity
  set cErr : ℝ := (Aact ^ 2 * (Cl + Cc) + 1) * (125 * (D.la + D.lb) ^ 3) with hcErr
  -- Choose level K large enough for asymptotics, R ≥ max R0 1, and X Y² > cErr / cVert
  obtain ⟨K1, hK1⟩ := pow_unbounded_of_gt_one hl1_gt1 (max R0 1 / ellMin D)
  have hq : 1 < lam1 * lam2 ^ 2 := by linarith [lam1_mul_lam2_sq_gt_three]
  obtain ⟨K2, hK2⟩ := pow_unbounded_of_gt_one hq (cErr / cVert)
  set K := max K0 (max K1 K2)
  set X := lam1 ^ K
  set Y := lam2 ^ K
  set R := RK D K
  have hXpos : 0 < X := pow_pos hl1 K
  have hYpos : 0 < Y := pow_pos lam2_pos K
  -- Radius bounds: ellMin D * X ≤ R ≤ 5 * (la + lb) * X
  have hLa_ge : (ellMin D / 2) * X ≤ LaK D K := LaK_ge_linear D K
  have hLa_le := (LaK_le_linear D K).1
  have hLb_le := (LaK_le_linear D K).2
  have hLb_pos : 0 < LbK D K := LbK_pos D K
  have hR_ge_X : ellMin D * X ≤ R := by unfold R RK; linarith
  have hR_le_X : R ≤ 5 * (D.la + D.lb) * X := by unfold R RK; linarith
  have hR_big : max R0 1 ≤ R := by
    have hX1 : lam1 ^ K1 ≤ X := pow_le_pow_right₀ hl1_gt1.le (le_trans (le_max_left _ _) (le_max_right _ _))
    have hlt : max R0 1 < ellMin D * lam1 ^ K1 := by
      have := (div_lt_iff₀ hemin).mp hK1; linarith
    have hle : ellMin D * lam1 ^ K1 ≤ ellMin D * X := mul_le_mul_of_nonneg_left hX1 hemin.le
    linarith
  have hRR0 : R0 ≤ R := le_trans (le_max_left _ _) hR_big
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR_big
  have hR0' : 0 ≤ R := by linarith
  -- Choose box half-side M from the hyperuniformity assumption
  set M0 : ℝ := max (max C.T₁ C.T₂) (4 * PK D K)
  obtain ⟨M, hM, hvar⟩ := hR0 R hRR0 M0
  have hMT1 : C.T₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMT2 : C.T₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM4P : 4 * PK D K ≤ M := le_trans (le_max_right _ _) hM
  have hMpos : 0 < M := lt_of_lt_of_le C.hT₁ hMT1
  -- Choose block cutoff B covering both R + ellMax and lenG (subGN K VG)
  set B := ⌈(M + max (R + ellMax D) (lenG D (subGN K VG))) / ellMin D⌉₊
  have hB_all : M + max (R + ellMax D) (lenG D (subGN K VG)) ≤ (B : ℝ) * ellMin D := by
    have := Nat.le_ceil ((M + max (R + ellMax D) (lenG D (subGN K VG))) / ellMin D)
    rwa [div_le_iff₀ hemin] at this
  have hB_mod : M + R + ellMax D ≤ (B : ℝ) * ellMin D := by
    linarith [le_max_left (R + ellMax D) (lenG D (subGN K VG))]
  have hB_vert : M + lenG D (subGN K VG) ≤ (B : ℝ) * ellMin D := by
    linarith [le_max_right (R + ellMax D) (lenG D (subGN K VG))]
  -- Step 1: Uniform per-plane bound Bh = Cl * R + Cc
  set Bh : ℝ := Cl * R + Cc
  have hpl : ∀ s : Vec2, ∀ ρ, 0 ≤ ρ → ρ ≤ R →
      boxSpatialVar (latticeSet (shiftBasis C.bs s) C.T₁ C.T₂) M ρ (muPlane C ρ) ≤ Bh := by
    intro s ρ hρ0 hρR
    have h1 := hplane s ρ hρ0 M hMT1 hMT2
    have h2 : Cl * ρ ≤ Cl * R := mul_le_mul_of_nonneg_left hρR hCl.le
    linarith
  have hbox_low := boxVar3_lower_generic C M R (μ R) Bh hMpos hR0' B hB_mod hpl
  -- Step 2: Vertical variance lower bound ≥ 2 * cVert * X^4 * Y^2
  have hvert := vert_box_lower_generic D K (kapPlane C) (μ R) M B hM4P hB_vert
  have hDK_K := hDK K (le_max_left _ _)
  have hDK_sq : (|C_lead D| / 2 * X ^ 3 * Y) ^ 2 ≤ (DK_poly D X Y) ^ 2 := by
    rw [← sq_abs (DK_poly D X Y)]
    exact pow_le_pow_left₀ (by positivity) hDK_K 2
  have hDK_sq' : C_lead D ^ 2 / 4 * X ^ 6 * Y ^ 2 ≤ (DK_poly D X Y) ^ 2 := by
    have heq : (|C_lead D| / 2 * X ^ 3 * Y) ^ 2 = C_lead D ^ 2 / 4 * X ^ 6 * Y ^ 2 := by
      have : |C_lead D| ^ 2 = C_lead D ^ 2 := sq_abs _
      calc (|C_lead D| / 2 * X ^ 3 * Y) ^ 2 = |C_lead D| ^ 2 / 4 * X ^ 6 * Y ^ 2 := by ring
        _ = C_lead D ^ 2 / 4 * X ^ 6 * Y ^ 2 := by rw [this]
    linarith
  have hPK_le : PK D K ≤ 2 * (D.la + D.lb) * lam1 ^ 3 * X := PK_le_linear D K
  have hden_le : 8 * PK D K * LaK D K ≤ 32 * (D.la + D.lb) ^ 2 * lam1 ^ 3 * X ^ 2 := by
    have hPK0 : 0 < PK D K := PK_pos D K
    have hLa0 : 0 < LaK D K := LaK_pos D K
    have hmul : PK D K * LaK D K ≤ (2 * (D.la + D.lb) * lam1 ^ 3 * X) * (2 * (D.la + D.lb) * X) :=
      mul_le_mul hPK_le hLa_le hLa0.le (by positivity)
    nlinarith
  have hden_pos : 0 < 8 * PK D K * LaK D K := by
    have := PK_pos D K; have := LaK_pos D K; positivity
  have hvert2 : 2 * cVert * X ^ 4 * Y ^ 2 ≤
      1 / (2 * M) * ∫ y in (-M)..M, (kapPlane C * SvertG D R B y - μ R) ^ 2 := by
    refine le_trans ?_ hvert
    have hnum : kapPlane C ^ 2 * (C_lead D ^ 2 / 4 * X ^ 6 * Y ^ 2) ≤
        kapPlane C ^ 2 * (DK_poly D X Y) ^ 2 :=
      mul_le_mul_of_nonneg_left hDK_sq' (sq_nonneg _)
    have hstep1 : kapPlane C ^ 2 * (C_lead D ^ 2 / 4 * X ^ 6 * Y ^ 2) /
          (32 * (D.la + D.lb) ^ 2 * lam1 ^ 3 * X ^ 2) ≤
        kapPlane C ^ 2 * (DK_poly D X Y) ^ 2 / (8 * PK D K * LaK D K) := by
      calc kapPlane C ^ 2 * (C_lead D ^ 2 / 4 * X ^ 6 * Y ^ 2) /
            (32 * (D.la + D.lb) ^ 2 * lam1 ^ 3 * X ^ 2)
          ≤ kapPlane C ^ 2 * (C_lead D ^ 2 / 4 * X ^ 6 * Y ^ 2) / (8 * PK D K * LaK D K) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        _ ≤ kapPlane C ^ 2 * (DK_poly D X Y) ^ 2 / (8 * PK D K * LaK D K) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
    have heq : 2 * cVert * X ^ 4 * Y ^ 2 =
        kapPlane C ^ 2 * (C_lead D ^ 2 / 4 * X ^ 6 * Y ^ 2) /
          (32 * (D.la + D.lb) ^ 2 * lam1 ^ 3 * X ^ 2) := by
      rw [hcVert]; field_simp; ring
    linarith
  -- Step 3: Upper bound horizontal error + R^3 by cErr * X^3
  have hcAct_le : cAct D R ≤ Aact * R := by
    unfold cAct Aact
    have h1 : R + ellMax D ≤ (1 + ellMax D) * R := by nlinarith
    have h2 : 2 * (R + ellMax D) / ellMin D ≤ 2 * ((1 + ellMax D) * R) / ellMin D :=
      div_le_div_of_nonneg_right (by linarith) hemin.le
    have h3 : 2 * (R + ellMax D) / ellMin D + 1 ≤ (2 * (1 + ellMax D) / ellMin D + 1) * R := by
      have : 2 * ((1 + ellMax D) * R) / ellMin D = 2 * (1 + ellMax D) / ellMin D * R := by ring
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (mMax D))
    linarith
  have hBh_le : Bh ≤ (Cl + Cc) * R := by unfold Bh; nlinarith
  have hBh_nn : 0 ≤ Bh := by unfold Bh; positivity
  have hhoriz : (cAct D R) ^ 2 * Bh ≤ Aact ^ 2 * (Cl + Cc) * R ^ 3 := by
    have hsq : (cAct D R) ^ 2 ≤ (Aact * R) ^ 2 :=
      pow_le_pow_left₀ (cAct_nonneg D hR0') hcAct_le 2
    have hmul := mul_le_mul hsq hBh_le hBh_nn (sq_nonneg _)
    nlinarith
  have hR3_le : R ^ 3 ≤ 125 * (D.la + D.lb) ^ 3 * X ^ 3 := by
    have hpow := pow_le_pow_left₀ hR0' hR_le_X 3
    nlinarith
  have herr_tot : (cAct D R) ^ 2 * Bh + R ^ 3 ≤ cErr * X ^ 3 := by
    rw [hcErr]
    have h1 : (cAct D R) ^ 2 * Bh + R ^ 3 ≤ (Aact ^ 2 * (Cl + Cc) + 1) * R ^ 3 := by linarith
    have h2 : (Aact ^ 2 * (Cl + Cc) + 1) * R ^ 3 ≤
        (Aact ^ 2 * (Cl + Cc) + 1) * (125 * (D.la + D.lb) ^ 3 * X ^ 3) :=
      mul_le_mul_of_nonneg_left hR3_le (by positivity)
    linarith
  -- Step 4: Contradiction from X Y² = (lam1 * lam2²) ^ K > cErr / cVert
  have hqK : cErr / cVert < X * Y ^ 2 := by
    have hpow : (lam1 * lam2 ^ 2) ^ K2 ≤ (lam1 * lam2 ^ 2) ^ K :=
      pow_le_pow_right₀ hq.le (le_trans (le_max_right _ _) (le_max_right _ _))
    have heq : (lam1 * lam2 ^ 2) ^ K = X * Y ^ 2 := by
      simp only [X, Y, mul_pow, ← pow_mul, mul_comm 2 K]
    linarith
  have hstrict : cErr < cVert * (X * Y ^ 2) := by
    have := (div_lt_iff₀ hcVert_pos).mp hqK; linarith
  have hcontra : cErr * X ^ 3 < cVert * X ^ 4 * Y ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hstrict (pow_pos hXpos 3)
    nlinarith
  linarith

/-! ### 3. Explicit 2D Σ7 CSL hexagonal lattice crystal (`Γ = Σ7`) -/

/-- Horizontal period `T₁ = √7` of the 2D Σ7 CSL hexagonal lattice. -/
def T1_CSL : ℝ := Real.sqrt 7

/-- Vertical period `T₂ = √21` of the 2D Σ7 CSL hexagonal lattice (rectangular supercell). -/
def T2_CSL : ℝ := Real.sqrt 21

/-- Two-point basis `{(0, 0), (√7 / 2, √21 / 2)}` representing the hexagonal lattice `Γ = Σ7`
as the rectangular crystal `bsCSL + √7 ℤ × √21 ℤ`. -/
def bsCSL : Finset (ℝ × ℝ) := {(0, 0), (T1_CSL / 2, T2_CSL / 2)}

lemma T1_CSL_pos : 0 < T1_CSL := Real.sqrt_pos.mpr (by norm_num)
lemma T2_CSL_pos : 0 < T2_CSL := Real.sqrt_pos.mpr (by norm_num)
lemma bsCSL_nonempty : bsCSL.Nonempty := ⟨(0, 0), by simp [bsCSL]⟩

lemma bsCSL_card : bsCSL.card = 2 := by
  unfold bsCSL
  rw [Finset.card_pair]
  intro h
  have h1 : (0 : ℝ) = T1_CSL / 2 := congrArg Prod.fst h
  linarith [T1_CSL_pos]

/-- Injectivity of the rectangular-crystal representation of `Γ = Σ7`. -/
theorem sigma7CSL_latInj : LatInj bsCSL T1_CSL T2_CSL := by
  have hT1 := T1_CSL_pos
  have hT2 := T2_CSL_pos
  have hhalf : ∀ k : ℤ, (k : ℝ) ≠ 1 / 2 := by
    intro k hk
    have h2 : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hz : 2 * k = 1 := Int.cast_injective h2
    omega
  intro b hb b' hb' m₁ m₂ m₁' m₂' heq
  simp only [bsCSL, Finset.mem_insert, Finset.mem_singleton] at hb hb'
  simp only [Prod.mk.injEq] at heq
  rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl
  · refine ⟨rfl, ?_, ?_⟩
    · have h1 : (m₁ : ℝ) = (m₁' : ℝ) := mul_right_cancel₀ hT1.ne' (by linarith [heq.1])
      exact Int.cast_injective h1
    · have h2 : (m₂ : ℝ) = (m₂' : ℝ) := mul_right_cancel₀ hT2.ne' (by linarith [heq.2])
      exact Int.cast_injective h2
  · exfalso
    have h1 : ((m₁ - m₁' : ℤ) : ℝ) * T1_CSL = (1 / 2 : ℝ) * T1_CSL := by
      push_cast; linarith [heq.1]
    exact hhalf (m₁ - m₁') (mul_right_cancel₀ hT1.ne' h1)
  · exfalso
    have h1 : ((m₁' - m₁ : ℤ) : ℝ) * T1_CSL = (1 / 2 : ℝ) * T1_CSL := by
      push_cast; linarith [heq.1]
    exact hhalf (m₁' - m₁) (mul_right_cancel₀ hT1.ne' h1)
  · refine ⟨rfl, ?_, ?_⟩
    · have h1 : (m₁ : ℝ) = (m₁' : ℝ) := mul_right_cancel₀ hT1.ne' (by linarith [heq.1])
      exact Int.cast_injective h1
    · have h2 : (m₂ : ℝ) = (m₂' : ℝ) := mul_right_cancel₀ hT2.ne' (by linarith [heq.2])
      exact Int.cast_injective h2

/-- Exact covolume of the 2D Σ7 CSL hexagonal lattice: `|det Γ| = (√7 · √21) / 2 = 7√3 / 2`. -/
theorem sigma7CSL_covolume : (T1_CSL * T2_CSL) / (bsCSL.card : ℝ) = 7 * Real.sqrt 3 / 2 := by
  rw [bsCSL_card]; unfold T1_CSL T2_CSL
  have hmul : Real.sqrt 7 * Real.sqrt 21 = 7 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7),
        show (7 : ℝ) * 21 = 7 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hmul]; norm_num

/-- Construct a `CrystalLaminateData` directly over the 2D Σ7 CSL hexagonal lattice `Γ = Σ7`. -/
def mkSigma7CSLData (blk : BlockData) (shifts : (x : Bool) → Fin (blk.offs x).length → Vec2)
    (hdisj : ∀ (x : Bool) (r₁ r₂ : Fin (blk.offs x).length),
      ∀ b₁ ∈ bsCSL, ∀ b₂ ∈ bsCSL, ∀ (m₁ m₂ m₁' m₂' : ℤ),
      (blk.offs x)[r₁] = (blk.offs x)[r₂] →
      (((shifts x r₁).1 + b₁.1 + m₁ * T1_CSL, (shifts x r₁).2 + b₁.2 + m₂ * T2_CSL) : Vec2) =
      ((shifts x r₂).1 + b₂.1 + m₁' * T1_CSL, (shifts x r₂).2 + b₂.2 + m₂' * T2_CSL) →
      r₁ = r₂ ∧ b₁ = b₂ ∧ m₁ = m₁' ∧ m₂ = m₂') : CrystalLaminateData :=
  ⟨blk, shifts, bsCSL, bsCSL_nonempty, T1_CSL, T2_CSL, T1_CSL_pos, T2_CSL_pos,
    sigma7CSL_latInj, hdisj⟩

/-! ### 4. Specialization to the 3D Σ7-twist FCC laminate (Theorem 5.4(3)) -/

/-- For the 3D Σ7-twist FCC block parameters (`m_a = 56`, `m_b = 63`, `ℓ_a ∈ [6.82, 6.83]`,
`ℓ_b ∈ [7.64, 7.65]`), the density determinant satisfies `ℓ_a m_b - ℓ_b m_a ≥ 1.26 > 0`. -/
lemma sigma7Twist3D_det_pos (D : BlockData)
    (hma : (D.offs false).length = 56) (hmb : (D.offs true).length = 63)
    (hla_lo : 682 / 100 ≤ D.la) (hlb_hi : D.lb ≤ 765 / 100) :
    (126 : ℝ) / 100 ≤ D.la * m0G D true - D.lb * m0G D false := by
  unfold m0G
  rw [hma, hmb]
  norm_num
  linarith

/-- **Theorem 5.4(3) (3D Σ7-twist FCC non-hyperuniformity)**:
any 3D crystal laminate `C` with `m_a = 56` orbits in block `a`, `m_b = 63` orbits in block `b`,
and Krawczyk-certified heights `ℓ_a ∈ [6.82, 6.83]`, `ℓ_b ∈ [7.64, 7.65]` (in particular the
3D Σ7-twist FCC packing over `Γ = Σ7` stacked along `a ↦ a^5 b, b ↦ ab`) is not hyperuniform. -/
theorem sigma7Twist3D_not_hyperuniform (C : CrystalLaminateData)
    (hma : (C.blk.offs false).length = 56) (hmb : (C.blk.offs true).length = 63)
    (hla_lo : 682 / 100 ≤ C.blk.la) (hlb_hi : C.blk.lb ≤ 765 / 100) :
    ¬ IsHyperuniform3 (lam3D C) := by
  apply generic3D_not_hyperuniform C
  have hpos := sigma7Twist3D_det_pos C.blk hma hmb hla_lo hlb_hi
  linarith

/-- Explicit specialization over the 2D Σ7 CSL hexagonal lattice `Γ = Σ7` (`bsCSL, √7, √21`). -/
theorem sigma7Twist3D_csl_not_hyperuniform (blk : BlockData)
    (shifts : (x : Bool) → Fin (blk.offs x).length → Vec2)
    (hdisj : ∀ (x : Bool) (r₁ r₂ : Fin (blk.offs x).length),
      ∀ b₁ ∈ bsCSL, ∀ b₂ ∈ bsCSL, ∀ (m₁ m₂ m₁' m₂' : ℤ),
      (blk.offs x)[r₁] = (blk.offs x)[r₂] →
      (((shifts x r₁).1 + b₁.1 + m₁ * T1_CSL, (shifts x r₁).2 + b₁.2 + m₂ * T2_CSL) : Vec2) =
      ((shifts x r₂).1 + b₂.1 + m₁' * T1_CSL, (shifts x r₂).2 + b₂.2 + m₂' * T2_CSL) →
      r₁ = r₂ ∧ b₁ = b₂ ∧ m₁ = m₁' ∧ m₂ = m₂')
    (hma : (blk.offs false).length = 56) (hmb : (blk.offs true).length = 63)
    (hla_lo : 682 / 100 ≤ blk.la) (hlb_hi : blk.lb ≤ 765 / 100) :
    ¬ IsHyperuniform3 (lam3D (mkSigma7CSLData blk shifts hdisj)) :=
  sigma7Twist3D_not_hyperuniform (mkSigma7CSLData blk shifts hdisj) hma hmb hla_lo hlb_hi

end

end TorquatoStillinger.Generic3D
