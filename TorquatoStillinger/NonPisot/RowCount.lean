module

public import TorquatoStillinger.NonHyperuniform

@[expose] public section


/-!
# Step 0: pointwise row reduction of ball counts

For any `ω`, centre `x` and radius `R ≥ 0`, the exact disk count differs from the sum of
horizontal chord lengths `Σ_rows chordLen R (y_row - x.2)` by at most `18` per block meeting the
horizontal strip `[x.2 - R, x.2 + R]`.
-/

namespace TorquatoStillinger

open MeasureTheory

noncomputable section

/-- Vertical coordinate of row `(n, isD, k)`. -/
def rowY (ω : ℤ → Bool) (n : ℤ) (isD : Bool) (k : ℕ) : ℝ :=
  if isD then blockBaseY ω n + slabSpan (blockH (ω n)) + (k : ℝ) * dy1
  else blockBaseY ω n + (k : ℝ) * dy1

/-- Horizontal offset of row `(n, isD, k)`. -/
def rowX0 (ω : ℤ → Bool) (n : ℤ) (isD : Bool) (k : ℕ) : ℝ :=
  if isD then ((blockH (ω n) - 1 : ℕ) : ℝ) * dx1 + L / 2 - (k : ℝ) * dx1 else (k : ℝ) * dx1

lemma sitePos_row (ω : ℤ → Bool) (n : ℤ) (isD : Bool) (k : ℕ) (hk : k < blockH (ω n)) (m : ℤ) :
    sitePos ω ⟨n, isD, k, hk, m⟩ = ((m : ℝ) * L + rowX0 ω n isD k, rowY ω n isD k) := by
  unfold sitePos rowX0 rowY
  cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ext <;> simp <;> ring

lemma rowY_in_block (ω : ℤ → Bool) (n : ℤ) (isD : Bool) (k : ℕ) (hk : k < blockH (ω n)) :
    blockBaseY ω n ≤ rowY ω n isD k ∧ rowY ω n isD k < blockBaseY ω (n + 1) := by
  have h := sitePos_y_in_block ω ⟨n, isD, k, hk, 0⟩
  rw [sitePos_row] at h
  exact h

/-- Sum of chord lengths over the `2 H` rows of block `n`, for window height `y`. -/
def rowChord (ω : ℤ → Bool) (R y : ℝ) (n : ℤ) : ℝ :=
  ∑ k ∈ Finset.range (blockH (ω n)),
    (chordLen R (rowY ω n false k - y) + chordLen R (rowY ω n true k - y))

/-- Block `n` meets the strip `[y - R, y + R]`. -/
def blockMeets (ω : ℤ → Bool) (y R : ℝ) (n : ℤ) : Prop :=
  blockBaseY ω n ≤ y + R ∧ y - R ≤ blockBaseY ω (n + 1)

instance (ω : ℤ → Bool) (y R : ℝ) (n : ℤ) : Decidable (blockMeets ω y R n) := Classical.dec _

/-! ### Counting integers in an interval -/

lemma int_count_bound (T : Finset ℤ) (α β : ℝ) (hαβ : α ≤ β)
    (hT : ∀ m : ℤ, α ≤ (m : ℝ) → (m : ℝ) ≤ β → m ∈ T) :
    |((T.filter (fun m : ℤ => α ≤ (m : ℝ) ∧ (m : ℝ) ≤ β)).card : ℝ) - (β - α)| ≤ 1 := by
  have hEq : T.filter (fun m : ℤ => α ≤ (m : ℝ) ∧ (m : ℝ) ≤ β) = Finset.Icc ⌈α⌉ ⌊β⌋ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    exact ⟨fun h => h.2, fun h => ⟨hT m h.1 h.2, h⟩⟩
  rw [hEq, Int.card_Icc]
  have h1 := Int.floor_le β
  have h2 := Int.lt_floor_add_one β
  have h3 := Int.le_ceil α
  have h4 := Int.ceil_lt_add_one α
  rcases le_or_gt 0 (⌊β⌋ + 1 - ⌈α⌉) with h | h
  · have hc : (((⌊β⌋ + 1 - ⌈α⌉).toNat : ℕ) : ℝ) = (((⌊β⌋ + 1 - ⌈α⌉ : ℤ)) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    rw [hc]; push_cast
    rw [abs_le]; constructor <;> linarith
  · rw [Int.toNat_of_nonpos (le_of_lt h)]
    have h' : ((⌊β⌋ + 1 - ⌈α⌉ : ℤ) : ℝ) < 0 := by exact_mod_cast h
    push_cast at h'
    simp only [Nat.cast_zero, zero_sub, abs_neg]
    rw [abs_le]; constructor <;> linarith

/-- Number of lattice points `m L + a` (`m ∈ T`) within distance `c` of `x₀`, versus `2c/L`. -/
lemma row_count_bound (T : Finset ℤ) (a x0 R d : ℝ) (hR : 0 ≤ R)
    (hT : ∀ m : ℤ, ((m : ℝ) * L + a - x0) ^ 2 + d ^ 2 ≤ R ^ 2 → m ∈ T) :
    |((T.filter (fun m : ℤ => ((m : ℝ) * L + a - x0) ^ 2 + d ^ 2 ≤ R ^ 2)).card : ℝ) -
        chordLen R d| ≤ (if d ^ 2 ≤ R ^ 2 then 1 else 0) := by
  have hL := L_pos
  by_cases hd : d ^ 2 ≤ R ^ 2
  · rw [if_pos hd]
    set c := Real.sqrt (R ^ 2 - d ^ 2) with hc
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hcsq : c ^ 2 = R ^ 2 - d ^ 2 := Real.sq_sqrt (by linarith)
    have hchord : chordLen R d = ((x0 - a + c) / L) - ((x0 - a - c) / L) := by
      unfold chordLen
      rw [max_eq_left (by linarith), ← hc]
      field_simp; ring
    have hiff : ∀ m : ℤ, ((m : ℝ) * L + a - x0) ^ 2 + d ^ 2 ≤ R ^ 2 ↔
        (x0 - a - c) / L ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x0 - a + c) / L := by
      intro m
      rw [div_le_iff₀ hL, le_div_iff₀ hL]
      constructor
      · intro h
        have h2 : ((m : ℝ) * L + a - x0) ^ 2 ≤ c ^ 2 := by rw [hcsq]; linarith
        obtain ⟨h3, h4⟩ := abs_le_of_sq_le_sq' h2 hc0
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        have : ((m : ℝ) * L + a - x0) ^ 2 ≤ c ^ 2 := by nlinarith
        linarith
    have hfilter : T.filter (fun m : ℤ => ((m : ℝ) * L + a - x0) ^ 2 + d ^ 2 ≤ R ^ 2) =
        T.filter (fun m : ℤ => (x0 - a - c) / L ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x0 - a + c) / L) := by
      ext m; simp only [Finset.mem_filter, hiff m]
    rw [hfilter, hchord]
    apply int_count_bound
    · rw [div_le_div_iff_of_pos_right hL]; linarith
    · intro m h1 h2; exact hT m ((hiff m).mpr ⟨h1, h2⟩)
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hd)]
    have hempty : T.filter (fun m : ℤ => ((m : ℝ) * L + a - x0) ^ 2 + d ^ 2 ≤ R ^ 2) = ∅ := by
      ext m; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h; exact hd (by nlinarith [sq_nonneg ((m : ℝ) * L + a - x0)])
    have hchord : chordLen R d = 0 := by
      unfold chordLen; rw [max_eq_right (by linarith), Real.sqrt_zero, mul_zero]
    rw [hempty, hchord]; simp

/-! ### Regrouping the ball count by rows -/

lemma blockCellSites_nodup (ω : ℤ → Bool) (n m : ℤ) : (blockCellSites ω n m).Nodup := by
  unfold blockCellSites
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange _).map (fun a b h => Fin.ext (by simp at h; exact h)),
          (List.nodup_finRange _).map (fun a b h => Fin.ext (by simp at h; exact h)), ?_⟩
  intro u hu v hv huv
  simp only [List.mem_map] at hu hv
  rcases hu with ⟨_, _, rfl⟩; rcases hv with ⟨_, _, rfl⟩
  have := congrArg Site.isD huv; simp at this

lemma sum_finRange_dite (N : ℕ) (f : (k : ℕ) → k < N → ℝ) :
    ((List.finRange N).map (fun k : Fin N => f k.val k.isLt)).sum =
      ∑ k ∈ Finset.range N, (if hk : k < N then f k hk else 0) := by
  rw [← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_range (fun k => if hk : k < N then f k hk else 0)]
  apply Finset.sum_congr rfl; intro i _; simp [i.isLt]

/-- Indicator sum over one cell `(n, m)` splits into the U and D rows. -/
lemma cell_sum (ω : ℤ → Bool) (n m : ℤ) (g : Site ω → ℝ) :
    ∑ i ∈ (blockCellSites ω n m).toFinset, g i =
      ∑ k ∈ Finset.range (blockH (ω n)),
        ((if hk : k < blockH (ω n) then g ⟨n, false, k, hk, m⟩ else 0) +
         (if hk : k < blockH (ω n) then g ⟨n, true, k, hk, m⟩ else 0)) := by
  rw [List.sum_toFinset _ (blockCellSites_nodup ω n m)]
  unfold blockCellSites
  rw [List.map_append, List.sum_append, Finset.sum_add_distrib, List.map_map, List.map_map]
  exact congrArg₂ (· + ·) (sum_finRange_dite _ (fun k hk => g ⟨n, false, k, hk, m⟩))
    (sum_finRange_dite _ (fun k hk => g ⟨n, true, k, hk, m⟩))

/-- **Step 0.** Ball count versus row chord sum. -/
theorem ballCount_rows (ω : ℤ → Bool) (x : Vec2) (R : ℝ) (hR : 0 ≤ R) :
    ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B →
      |(ballCount (Sigma7Packing ω) x R : ℝ) - ∑ n ∈ Finset.Ico (-(B : ℤ)) B, rowChord ω R x.2 n| ≤
        ∑ n ∈ Finset.Ico (-(B : ℤ)) B, (if blockMeets ω x.2 R n then (18 : ℝ) else 0) := by
  classical
  have hM0 : 0 ≤ max |x.1| |x.2| := le_trans (abs_nonneg _) (le_max_left _ _)
  obtain ⟨B0, hB0, _⟩ := uniform_box_bound ω (max |x.1| |x.2|) R hM0 hR
  refine ⟨B0, fun B hB => ?_⟩
  have hbox : ∀ i : Site ω, distSq (sitePos ω i) x ≤ R ^ 2 →
      -(B : ℤ) ≤ i.blk ∧ i.blk < B ∧ -(B : ℤ) ≤ i.horz ∧ i.horz < B := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hB0 x (le_max_left _ _) (le_max_right _ _) i hi
    have : (B0 : ℤ) ≤ B := by exact_mod_cast hB
    omega
  -- ballCount as a sum over siteBox B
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
  -- regroup siteBox = ⋃ cells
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
  rw [hcount, hregroup]
  unfold rowChord
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n hn => ?_)
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  -- each row contributes ≤ 1, and only if the block meets the strip
  have hrow : ∀ (isD : Bool) (k : ℕ), k < blockH (ω n) →
      |((T.filter (fun m : ℤ => ((m : ℝ) * L + rowX0 ω n isD k - x.1) ^ 2 +
          (rowY ω n isD k - x.2) ^ 2 ≤ R ^ 2)).card : ℝ) - chordLen R (rowY ω n isD k - x.2)| ≤
        (if blockMeets ω x.2 R n then 1 else 0) := by
    intro isD k hk
    refine le_trans (row_count_bound T _ x.1 R _ hR ?_) ?_
    · intro m hm
      have hd : distSq (sitePos ω ⟨n, isD, k, hk, m⟩) x ≤ R ^ 2 := by
        rw [sitePos_row]; unfold distSq normSq dot vsub; simpa [sq] using hm
      have := hbox _ hd
      simp only [T, Finset.mem_Ico]; exact ⟨this.2.2.1, this.2.2.2⟩
    · split_ifs with h1 h2 h2 <;> norm_num
      apply h2
      have hy := rowY_in_block ω n isD k hk
      have habs : |rowY ω n isD k - x.2| ≤ R := by
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq hR]
        exact Real.sqrt_le_sqrt h1
      rw [abs_le] at habs
      exact ⟨by linarith, by linarith⟩
  calc ∑ k ∈ Finset.range (blockH (ω n)),
        |((T.filter (fun m : ℤ => ((m : ℝ) * L + rowX0 ω n false k - x.1) ^ 2 +
            (rowY ω n false k - x.2) ^ 2 ≤ R ^ 2)).card : ℝ) +
          ((T.filter (fun m : ℤ => ((m : ℝ) * L + rowX0 ω n true k - x.1) ^ 2 +
            (rowY ω n true k - x.2) ^ 2 ≤ R ^ 2)).card : ℝ) -
          (chordLen R (rowY ω n false k - x.2) + chordLen R (rowY ω n true k - x.2))|
      ≤ ∑ k ∈ Finset.range (blockH (ω n)), 2 * (if blockMeets ω x.2 R n then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum; intro k hk
        rw [Finset.mem_range] at hk
        have h1 := hrow false k hk; have h2 := hrow true k hk
        set cU := ((T.filter (fun m : ℤ => ((m : ℝ) * L + rowX0 ω n false k - x.1) ^ 2 +
            (rowY ω n false k - x.2) ^ 2 ≤ R ^ 2)).card : ℝ)
        set cD := ((T.filter (fun m : ℤ => ((m : ℝ) * L + rowX0 ω n true k - x.1) ^ 2 +
            (rowY ω n true k - x.2) ^ 2 ≤ R ^ 2)).card : ℝ)
        set fU := chordLen R (rowY ω n false k - x.2)
        set fD := chordLen R (rowY ω n true k - x.2)
        have heq : cU + cD - (fU + fD) = (cU - fU) + (cD - fD) := by ring
        rw [heq]
        exact le_trans (abs_add_le _ _) (by linarith)
    _ = (blockH (ω n) : ℝ) * (2 * (if blockMeets ω x.2 R n then (1 : ℝ) else 0)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (if blockMeets ω x.2 R n then (18 : ℝ) else 0) := by
        have hH : (blockH (ω n) : ℝ) ≤ 9 := by exact_mod_cast blockH_le_nine (ω n)
        split_ifs <;> nlinarith

end

end TorquatoStillinger
