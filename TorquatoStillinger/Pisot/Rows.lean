module

public import TorquatoStillinger.Pisot.Chord
public import TorquatoStillinger.NonPisot.BlockReduce

@[expose] public section


/-!
# Exact row decomposition of the disk count

* `rowCnt R y a x`: exact number of lattice points `mL + a` of the row at height `y` in the disk
  `B(x, R)`, as `⌊u + w⌋ - ⌈u - w⌉ + 1` (`u = (x₁ - a)/L`, `w = √(R² - (y - x₂)²)/L`);
* `rowErr = rowCnt - chordLen`, `|rowErr| ≤ 1`, measurable, `= -s(u + w) + s(u - w)` off a
  countable set of `x₁`;
* `ballCount_eq_rows`: on a box, `ballCount = Σ_{rows} rowCnt` exactly;
* `rows_near_card`: at most `18 (2D/h_A + 3)` rows lie within `D` of any height.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set

/-- Half-width (in lattice units) of the chord of row height `y` in the disk at height `x₂`. -/
def rowW (R y x2 : ℝ) : ℝ := sqc R y x2 / L

/-- Exact lattice count of one row. -/
def rowCnt (R y a : ℝ) (x : Vec2) : ℝ :=
  if (y - x.2) ^ 2 ≤ R ^ 2 then
    ((⌊(x.1 - a) / L + rowW R y x.2⌋ - ⌈(x.1 - a) / L - rowW R y x.2⌉ + 1 : ℤ) : ℝ)
  else 0

/-- Row error. -/
def rowErr (R y a : ℝ) (x : Vec2) : ℝ := rowCnt R y a x - chordLen R (y - x.2)

lemma chordLen_eq_sqc (R y x2 : ℝ) : chordLen R (y - x2) = 2 * rowW R y x2 := by
  unfold chordLen rowW sqc
  rcases le_total 0 (R ^ 2 - (y - x2) ^ 2) with h | h
  · rw [max_eq_left h]; ring
  · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero'.mpr h]; ring

lemma rowW_nonneg (R y x2 : ℝ) : 0 ≤ rowW R y x2 := div_nonneg (Real.sqrt_nonneg _) L_pos.le

/-- The lattice count via a finite filter equals `rowCnt`. -/
lemma card_filter_eq_rowCnt (T : Finset ℤ) (R y a : ℝ) (x : Vec2) (_hR : 0 ≤ R)
    (hT : ∀ m : ℤ, ((m : ℝ) * L + a - x.1) ^ 2 + (y - x.2) ^ 2 ≤ R ^ 2 → m ∈ T) :
    ((T.filter (fun m : ℤ => ((m : ℝ) * L + a - x.1) ^ 2 + (y - x.2) ^ 2 ≤ R ^ 2)).card : ℝ) =
      rowCnt R y a x := by
  have hL := L_pos
  unfold rowCnt
  split_ifs with hd
  · set c := Real.sqrt (R ^ 2 - (y - x.2) ^ 2) with hc
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hcsq : c ^ 2 = R ^ 2 - (y - x.2) ^ 2 := Real.sq_sqrt (by linarith)
    have hw : rowW R y x.2 = c / L := rfl
    have hiff : ∀ m : ℤ, ((m : ℝ) * L + a - x.1) ^ 2 + (y - x.2) ^ 2 ≤ R ^ 2 ↔
        (x.1 - a) / L - c / L ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x.1 - a) / L + c / L := by
      intro m
      rw [← sub_div, ← add_div, div_le_iff₀ hL, le_div_iff₀ hL]
      constructor
      · intro h
        have h2 : ((m : ℝ) * L + a - x.1) ^ 2 ≤ c ^ 2 := by rw [hcsq]; linarith
        obtain ⟨h3, h4⟩ := abs_le_of_sq_le_sq' h2 hc0
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        have : ((m : ℝ) * L + a - x.1) ^ 2 ≤ c ^ 2 := by nlinarith
        linarith
    have hEq : T.filter (fun m : ℤ => ((m : ℝ) * L + a - x.1) ^ 2 + (y - x.2) ^ 2 ≤ R ^ 2) =
        Finset.Icc ⌈(x.1 - a) / L - c / L⌉ ⌊(x.1 - a) / L + c / L⌋ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Int.ceil_le, Int.le_floor, hiff m]
      exact ⟨fun h => h.2, fun h => ⟨hT m ((hiff m).mpr h), h⟩⟩
    rw [hEq, Int.card_Icc, hw]
    have h3 : (x.1 - a) / L - c / L ≤ (x.1 - a) / L + c / L := by
      have : 0 ≤ c / L := div_nonneg hc0 hL.le
      linarith
    have hle : ⌈(x.1 - a) / L - c / L⌉ ≤ ⌊(x.1 - a) / L + c / L⌋ + 1 :=
      (Int.ceil_le_floor_add_one _).trans (by have := Int.floor_mono h3; omega)
    have hz : 0 ≤ ⌊(x.1 - a) / L + c / L⌋ + 1 - ⌈(x.1 - a) / L - c / L⌉ := by omega
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
    push_cast; ring
  · have hempty : T.filter (fun m : ℤ => ((m : ℝ) * L + a - x.1) ^ 2 + (y - x.2) ^ 2 ≤ R ^ 2) = ∅ := by
      ext m; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h; exact hd (by nlinarith [sq_nonneg ((m : ℝ) * L + a - x.1)])
    rw [hempty]; simp

/-- `|rowErr| ≤ 1`. -/
lemma abs_rowErr_le (R y a : ℝ) (x : Vec2) : |rowErr R y a x| ≤ 1 := by
  unfold rowErr rowCnt
  rw [chordLen_eq_sqc]
  have hw := rowW_nonneg R y x.2
  split_ifs with hd
  · push_cast
    set u := (x.1 - a) / L; set w := rowW R y x.2
    have h1 := Int.floor_le (u + w)
    have h2 := Int.lt_floor_add_one (u + w)
    have h3 := Int.le_ceil (u - w)
    have h4 := Int.ceil_lt_add_one (u - w)
    rw [abs_le]; constructor <;> linarith
  · have : rowW R y x.2 = 0 := by
      unfold rowW sqc
      rw [Real.sqrt_eq_zero'.mpr (by push_neg at hd; linarith), zero_div]
    rw [this]; simp

lemma rowErr_measurable (R y a : ℝ) : Measurable (rowErr R y a) := by
  unfold rowErr rowCnt
  apply Measurable.sub
  · apply Measurable.ite
    · exact measurableSet_le (by fun_prop) (by fun_prop)
    · apply Measurable.comp (g := fun z : ℤ => (z : ℝ)) (by fun_prop)
      apply Measurable.add_const
      apply Measurable.sub
      · exact Int.measurable_floor.comp (by unfold rowW sqc; fun_prop)
      · exact Int.measurable_ceil.comp (by unfold rowW sqc; fun_prop)
    · exact measurable_const
  · exact (continuous_chordLen R).measurable.comp (measurable_const.sub measurable_snd)

/-- Off a countable set of `x₁`, the row error is a difference of sawtooths. -/
lemma rowErr_eq_saw (R y a : ℝ) (x : Vec2) (hd : |y - x.2| ≤ R)
    (hf : Int.fract ((x.1 - a) / L - rowW R y x.2) ≠ 0) :
    rowErr R y a x = -saw ((x.1 - a) / L + rowW R y x.2) + saw ((x.1 - a) / L - rowW R y x.2) := by
  unfold rowErr rowCnt
  rw [if_pos (by nlinarith [sq_abs (y - x.2), abs_nonneg (y - x.2)]), count_eq_saw _ _ hf,
    chordLen_eq_sqc]
  ring

lemma rowErr_out (R y a : ℝ) (x : Vec2) (hd : R < |y - x.2|) (hR : 0 ≤ R) : rowErr R y a x = 0 := by
  unfold rowErr rowCnt
  have h1 : ¬ (y - x.2) ^ 2 ≤ R ^ 2 := by
    intro h; have := abs_le_of_sq_le_sq' h hR; rw [← abs_le] at this; linarith
  rw [if_neg h1, chordLen_eq_sqc]
  have : rowW R y x.2 = 0 := by
    unfold rowW sqc
    rw [Real.sqrt_eq_zero'.mpr (by push_neg at h1; linarith), zero_div]
  rw [this]; ring

/-! ### Rows of the packing -/

/-- Row indices `(n, isD, k)` of blocks in `[-B, B)`. -/
def rowsIn (ω : ℤ → Bool) (B : ℕ) : Finset (ℤ × Bool × ℕ) :=
  ((Finset.Ico (-(B : ℤ)) B) ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.range 9)).filter
    (fun r => r.2.2 < blockH (ω r.1))

/-- Height and offset of a row. -/
def rY (ω : ℤ → Bool) (r : ℤ × Bool × ℕ) : ℝ := rowY ω r.1 r.2.1 r.2.2
def rA (ω : ℤ → Bool) (r : ℤ × Bool × ℕ) : ℝ := rowX0 ω r.1 r.2.1 r.2.2

lemma sum_rowsIn (ω : ℤ → Bool) (B : ℕ) (f : ℤ × Bool × ℕ → ℝ) :
    ∑ r ∈ rowsIn ω B, f r =
      ∑ n ∈ Finset.Ico (-(B : ℤ)) B, ∑ k ∈ Finset.range (blockH (ω n)), (f (n, false, k) + f (n, true, k)) := by
  unfold rowsIn
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl; intro n _
  rw [Finset.sum_product, Fintype.sum_bool]
  have hH : blockH (ω n) ≤ 9 := blockH_le_nine _
  have e : ∀ b : Bool, (∑ k ∈ Finset.range 9, if k < blockH (ω n) then f (n, b, k) else 0) =
      ∑ k ∈ Finset.range (blockH (ω n)), f (n, b, k) := by
    intro b
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp only [e]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _; ring

/-- **Exact ball count by rows** on the box `[-M, M]²`. -/
theorem ballCount_eq_rows (ω : ℤ → Bool) (M R : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∀ x : Vec2, |x.1| ≤ M → |x.2| ≤ M →
      (ballCount (Sigma7Packing ω) x R : ℝ) = ∑ r ∈ rowsIn ω B, rowCnt R (rY ω r) (rA ω r) x := by
  classical
  obtain ⟨B0, hB0, _⟩ := uniform_box_bound ω M R hM hR
  refine ⟨B0, fun B hB x hx1 hx2 => ?_⟩
  have hbox : ∀ i : Site ω, distSq (sitePos ω i) x ≤ R ^ 2 →
      -(B : ℤ) ≤ i.blk ∧ i.blk < B ∧ -(B : ℤ) ≤ i.horz ∧ i.horz < B := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hB0 x hx1 hx2 i hi
    have : (B0 : ℤ) ≤ B := by exact_mod_cast hB
    omega
  set T : Finset ℤ := Finset.Ico (-(B : ℤ)) B
  have hcount : (ballCount (Sigma7Packing ω) x R : ℝ) =
      ∑ i ∈ siteBox ω B, (if distSq (sitePos ω i) x ≤ R ^ 2 then (1 : ℝ) else 0) := by
    have hset : ballSet (Sigma7Packing ω) x R =
        sitePos ω '' ((siteBox ω B).filter (fun i => distSq (sitePos ω i) x ≤ R ^ 2) : Set (Site ω)) := by
      ext p
      simp only [ballSet, Sigma7Packing, closedDisk, Set.mem_inter_iff, Set.mem_range,
        Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, mem_siteBox]
      constructor
      · rintro ⟨⟨i, rfl⟩, hd⟩; exact ⟨i, ⟨hbox i hd, hd⟩, rfl⟩
      · rintro ⟨i, ⟨_, hd⟩, rfl⟩; exact ⟨⟨i, rfl⟩, hd⟩
    unfold ballCount
    rw [hset, Set.ncard_image_of_injective _ (sitePos_injective ω), Set.ncard_coe_finset,
      Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
  have hdisj : Set.PairwiseDisjoint ((T ×ˢ T : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
      (fun p => (blockCellSites ω p.1 p.2).toFinset) := by
    intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro i hip hiq
    simp only [List.mem_toFinset, blockCellSites, List.mem_append, List.mem_map] at hip hiq
    apply hpq
    rcases hip with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hiq with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
      simp only [Site.mk.injEq] at h <;> exact Prod.ext h.1.symm h.2.2.2.symm
  set ind : Site ω → ℝ := fun i => if distSq (sitePos ω i) x ≤ R ^ 2 then (1 : ℝ) else 0
  have hregroup : ∑ i ∈ siteBox ω B, ind i =
      ∑ n ∈ T, ∑ k ∈ Finset.range (blockH (ω n)),
        (((T.filter (fun m : ℤ => ((m : ℝ) * L + rowX0 ω n false k - x.1) ^ 2 +
            (rowY ω n false k - x.2) ^ 2 ≤ R ^ 2)).card : ℝ) +
         ((T.filter (fun m : ℤ => ((m : ℝ) * L + rowX0 ω n true k - x.1) ^ 2 +
            (rowY ω n true k - x.2) ^ 2 ≤ R ^ 2)).card : ℝ)) := by
    unfold siteBox
    rw [Finset.sum_biUnion hdisj, Finset.sum_product]
    apply Finset.sum_congr rfl; intro n _
    simp_rw [cell_sum ω n _ ind]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum]
    simp only [dif_pos hk]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro m _ <;>
      simp only [ind, sitePos_row, distSq, normSq, dot, vsub] <;> split_ifs <;> simp_all <;>
      first | (exfalso; nlinarith) | rfl | skip
  rw [hcount, hregroup, sum_rowsIn]
  apply Finset.sum_congr rfl; intro n _
  apply Finset.sum_congr rfl; intro k hk
  rw [Finset.mem_range] at hk
  have hrow : ∀ isD : Bool, ((T.filter (fun m : ℤ => ((m : ℝ) * L + rowX0 ω n isD k - x.1) ^ 2 +
      (rowY ω n isD k - x.2) ^ 2 ≤ R ^ 2)).card : ℝ) = rowCnt R (rowY ω n isD k) (rowX0 ω n isD k) x := by
    intro isD
    apply card_filter_eq_rowCnt T R _ _ x hR
    intro m hm
    have hd : distSq (sitePos ω ⟨n, isD, k, hk, m⟩) x ≤ R ^ 2 := by
      rw [sitePos_row]; unfold distSq normSq dot vsub; simpa [sq] using hm
    have := hbox _ hd
    simp only [T, Finset.mem_Ico]; exact ⟨this.2.2.1, this.2.2.2⟩
  simp only [rY, rA]
  rw [hrow false, hrow true]

/-! ### Counting rows near a height -/

lemma rY_in_block (ω : ℤ → Bool) (B : ℕ) (r : ℤ × Bool × ℕ) (hr : r ∈ rowsIn ω B) :
    blockBaseY ω r.1 ≤ rY ω r ∧ rY ω r < blockBaseY ω (r.1 + 1) := by
  unfold rowsIn at hr; rw [Finset.mem_filter] at hr
  exact rowY_in_block ω r.1 r.2.1 r.2.2 hr.2

lemma hB_lt_two_hA : hB < 2 * hA := by linarith [hA_gt, hB_lt7]

/-- At most `18 (2D/h_A + 3)` rows have height within `D` of `c`. -/
lemma rows_near_card (ω : ℤ → Bool) (B : ℕ) (c D : ℝ) (hD : 0 ≤ D) :
    (((rowsIn ω B).filter (fun r => |rY ω r - c| ≤ D)).card : ℝ) ≤ 18 * (2 * D / hA + 3) := by
  classical
  obtain ⟨n0, h01, h02⟩ := exists_block_of_y ω (c - D)
  have hA0 := hA_pos
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℕ, (2 * D + hB) / hA < K ∧ (K : ℝ) ≤ (2 * D + hB) / hA + 1 := by
    refine ⟨⌊(2 * D + hB) / hA⌋₊ + 1, ?_, ?_⟩
    · push_cast; exact Nat.lt_floor_add_one _
    · push_cast; linarith [Nat.floor_le (div_nonneg (by linarith [hB_pos]) hA0.le :
        0 ≤ (2 * D + hB) / hA)]
  set F := (rowsIn ω B).filter (fun r => |rY ω r - c| ≤ D)
  -- every such row lies in a block `n ∈ [n0, n0 + K)`
  have hblk : ∀ r ∈ F, r.1 ∈ Finset.Ico n0 (n0 + K) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨hy1, hy2⟩ := rY_in_block ω B r hr.1
    obtain ⟨hc1, hc2⟩ := abs_le.mp hr.2
    rw [Finset.mem_Ico]
    constructor
    · by_contra hlt; push_neg at hlt
      have := blockBaseY_mono ω (show r.1 + 1 ≤ n0 by omega)
      linarith
    · by_contra hge; push_neg at hge
      have h1 := blockBaseY_add_nat_ge ω n0 K
      have h2 := blockBaseY_mono ω hge
      have h3 : blockBaseY ω (n0 + 1) ≤ blockBaseY ω n0 + hB := by
        rw [blockBaseY_succ]; linarith [blockHeight_le_hB (ω n0)]
      have h4 : (K : ℝ) * hA > 2 * D + hB := by rwa [div_lt_iff₀ hA0] at hK1
      linarith
  -- fibres have at most 18 rows
  have hfib : ∀ n ∈ Finset.Ico n0 (n0 + K), (F.filter (fun r => r.1 = n)).card ≤ 18 := by
    intro n _
    have hsub : F.filter (fun r => r.1 = n) ⊆
        ({n} : Finset ℤ) ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.range 9) := by
      intro r hr
      simp only [Finset.mem_filter, F, rowsIn, Finset.mem_product, Finset.mem_Ico] at hr
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, true_and]
      exact ⟨hr.2, hr.1.1.1.2.2⟩
    refine le_trans (Finset.card_le_card hsub) ?_
    simp
  have hcard : F.card ≤ 18 * K := by
    rw [Finset.card_eq_sum_card_fiberwise hblk]
    calc ∑ n ∈ Finset.Ico n0 (n0 + K), (F.filter (fun r => r.1 = n)).card
        ≤ ∑ n ∈ Finset.Ico n0 (n0 + K), 18 := Finset.sum_le_sum hfib
      _ = 18 * K := by simp [mul_comm]
  have : (F.card : ℝ) ≤ 18 * K := by exact_mod_cast hcard
  have hBA : hB / hA < 2 := by rw [div_lt_iff₀ hA0]; linarith [hB_lt_two_hA]
  have e : (2 * D + hB) / hA = 2 * D / hA + hB / hA := add_div _ _ _
  nlinarith

end

end TorquatoStillinger
