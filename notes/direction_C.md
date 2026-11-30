# Direction C: 3D saturated strictly jammed laminates (numerical) + dimension-uniform heuristic

Status (2026-11-30):
- **Computer-assisted theorem (§6):** the packings are exact, strictly jammed and saturated, for every block sequence with n_k ≥ 3 (extended from n_k ≥ 5 in §8), finite periodic or bi-infinite (§7).
- Non-hyperuniformity of the a⁵b/ab ordering: numerical/heuristic only (§3.4, §6.5).
- Nothing here is formalized in Lean.

## 1. Construction

- Grains are FCC slabs of {111} triangular layers. The in-plane spacing is 1 and the layer step is h = √(2/3).
- Grain 1 (G1) has 3 layers and is unrotated. Grain 2 (G2) has n layers and is rotated by θ (cos θ = 13/14) about z, which gives a **Σ7 twist boundary**.
- The common in-plane cell is the CSL cell b1 = a1+2a2, b2 = R60 b1, with Gram matrix [[7, 3.5], [3.5, 7]] and 7 spheres per layer.
- Scripts:
  - `experiments/sigma7_twist3d.py`: builds the raw twist bicrystal.
  - `twist_refine.py`: does an exact minimax refinement of the interface shift.
  - `slp3d.py`: Torquato–Jiao SLP compression.
  - `run_slp2.py`: perturbs the start state (×1.04, noise 0.02) and then runs SLP.

## 2. What failed (lessons)

- **Raw twist boundary is unjammed.** At the optimal shift the gap is 0.9759 = √(1 − 1/21), against h = 0.8165. There are only 3 cross contacts per interface. Interface-layer spheres can lift (local rattlers), and the strict-jamming LP finds motions. Refining the shift does not help.
- **Rattler criterion:** "degree < 4" is not enough. Use "contact normals do not positively span ℝ³" (6 small LPs per sphere; see `local_rattlers`).
- **SLP from scratch on large cells stalls.** For (4,6), (6,6), (3,8) and the mixed multi-block cells, SLP returns to the unreconstructed or partially reconstructed twist state, with rattlers. Do not rely on SLP for big cells; glue instead (§3).
- **`max_hole` (Delaunay, reps=1) is unreliable for skewed cells.** Use `fastjam.max_hole` (random sampling plus pattern-search ascent, after reducing the cell basis).

## 3. What works

1. **SLP on (3, n), n = 3..7.** Each run gives a **strictly jammed, rattler-free** state.
   - The in-plane cell stays exactly the CSL cell; only a global rotation appears, which is canonicalized away.
   - G1 reconstructs: its layers buckle by about 0.1.
   - G2 stays perfect FCC.
   - Excess volume per interface is E = 0.8857146 (per cell of area 7√3/2) for every n, agreeing to 1e-9.
   - Contacts: 171 + 42(n − 3).
   - Block heights are 5.191190 + (n − 3)·h; that is, a block is a fixed interface unit plus n perfect layers.
   - The states are stored as `experiments/slp2_3_n_0.npy`.
2. **Gluing (`glue.py`).**
   - Canonicalize each S_n: rotate so the cell is (b1, b2) in the xy-plane, and translate so the G1 centroid is at 0.
   - The G1 grains of all S_n agree to about 1e-6, which is the SLP precision.
   - Stack the blocks of any sequence with offsets Σ L3(n_k).
   - Tested sequences: [3], [3,5], [3,3,5], [5,3,4], [3,7,4,6]. All are strictly jammed (LP max motion 0) with no rattlers and exactly additive contact counts.
3. **Substitution approximants (`glue_subst.py`, `fastjam.py`).**
   - Substitution a ↦ a⁵b, b ↦ ab (the formalized non-hyperuniform `Laminate3D` substitution), with blocks a = (3,3) and b = (3,5).
   - σ(a): 266 spheres. σ²(a): 1428 spheres, 5976 contacts.
   - Both are **strictly jammed** (sparse LP, 12 random objectives, all optima 0), have **no rattlers**, and are **saturated**: the largest hole is 0.728 < 1, so no unit sphere can be inserted.
4. **Non-hyperuniformity (`vert_check.py`).**
   - Block mass per height: 42/5.19119 = 8.0906 versus 56/6.82418 = 8.2061, which differ.
   - Var_vert/R³ for the a⁵b/ab block laminate: 0.33, 0.43, 1.09, 2.91, 4.89 at R = 10, 30, 100, 300, 1000. It grows like R^{≈0.6}; the predicted exponent is 0.67.
   - Controls with the same blocks all decay toward 0: Thue–Morse, Fibonacci, and the periodic (ab) sequence.
   - The horizontal part is O(R²) by the Lean `horiz3_torus` argument, since layers are CSL-periodic in-plane. (Strictly, that argument covers stacks of identical planar layers; G1 layers are buckled, so the block-level version is heuristic.)

**Conclusion (numerical).** The a⁵b/ab-ordered stacking of the two jammed Σ7-twist blocks gives a packing whose periodic approximants are all saturated and strictly jammed, while its density fluctuations grow like R^{3.67} > R³. If it survives certification, this is a 3D counterexample candidate to the Torquato–Stillinger conjecture. It is the 3D analogue of the 2D Σ7 laminate.

## 4. Open issues (as of §3; items 1–2 resolved in §6)

- **Exactness.**
  - Coordinates are only known to about 1e-6. Contacts are identified at tol 1e-7, with true gaps ≤ 1e-10 against the next pair at ≥ 1e-6.
  - The contact system is over-determined (171 contacts against 129 degrees of freedom for (3,3)), so the existence of an exact tangent configuration needs proof. Options: an algebraic solution of the interface unit (symmetry?), or interval Newton on a reduced system.
- **Infinite packing.**
  - Only periodic approximants were tested. Every finite sequence tested is jammed.
  - The next step is a locality argument: the jamming LP decouples into interface units plus FCC slabs, and each slab is rigid.
- **Bigger approximants.** σ³(a) has about 7.5k spheres; the LP should still be fine with the sparse version, but the run takes hours.

## 5. Dimension-uniform heuristic (any d)

Setup:
- The laminate in ℝ^d is a stacking of (d−1)-periodic layers or blocks along z.
- Vertical kernel: G_d(t) = (R² − t²)₊^{(d−1)/2}.
- Discrepancy of the block sequence: D(N) = Σ_{k<N} (m_{x_k} − ρ h_{x_k}).
- For a substitution with D ~ N^β, where β = ln|λ₂| / ln λ₁, Abel summation gives vertical part V ~ R^{β}·∫|G_d'| ~ R^{d−1+β}.

**Prediction:**
- Var_vert ~ R^{2(d−1)+2β}.
- Horizontal part is O(R^{d−1}) for any separated stacking (needs only the ball decay |B̂_R(K)|² ≲ R^{d−1}|K|^{−(d+1)}).
- Hyperuniform ⟺ 2(d−1) + 2β < d ⟺ **β < 1 − d/2**.

**Numerical check (`vert_d.py`).** The table shows the fitted versus predicted exponent of Var/R^d. All agree to within 0.12.

| substitution | β | d=3 | d=4 | d=5 |
|---|---|---|---|---|
| TM | −∞ | −1.00 | −1.00 | −3.00 |
| Fibonacci | −1 | −0.88 / −1 | 0.02 / 0 (critical, log) | 0.99 / 1 |
| aaab/ab | −0.436 | 0.06 / 0.13 | 1.12 / 1.13 | 2.16 / 2.13 |
| a⁵b/ab | −0.163 | 0.69 / 0.67 | 1.66 / 1.67 | 2.65 / 2.67 |
| abbb/aab (non-Pisot) | 0.300 | 1.62 / 1.60 | 2.63 / 2.60 | 3.63 / 3.60 |

**Consequences (dimension-free):**
- Non-Pisot substitutions (β ≥ 0) are non-hyperuniform in every d ≥ 2.
- For a nonsingular two-letter substitution, |λ₁λ₂| ≥ 1 gives β ≥ −1. Hence in d ≥ 4 only degenerate cases are hyperuniform: λ₂ = 0, as for TM, or a deviation vector with no λ₂-component. Fibonacci (β = −1) is exactly critical at d = 4.
- With k letters, β is the exponent of the largest eigenvalue on which the deviation vector m − ρh has a component.

**General principle (heuristic).** Suppose dimension d has a "gluable jammed interface unit": a strictly jammed periodic bicrystal family S_n whose interface excess E ≠ 0 does not depend on the slab thickness n, with additive gluing. Then every substitution with β > 1 − d/2 produces a saturated, strictly jammed, non-hyperuniform packing. The higher d is, the easier non-hyperuniformity becomes. The dimension-specific input is only the existence of the interface unit; here d = 3 via the Σ7 twist and SLP reconstruction. In d = 4 a natural candidate is a D4 or E-type slab with a coincidence rotation of the 3D layer lattice; this has not been tried.


## 6. Computer-assisted certification (mpmath interval arithmetic)

The blocks are (3,n): G1 has 3 layers (reconstructed) and G2 has n layers (rotated FCC). A glued sequence (n_1, …, n_K) is periodic in z.

**Theorem (computer-assisted).** For every finite sequence with all n_k ≥ 5 (n_k ≥ 3 after §8), the glued periodic packing
(i) exists exactly, with no overlaps;
(ii) is strictly jammed (Donev–Torquato–Stillinger–Connelly, first order) and has no rattlers;
(iii) is saturated, with hole radius ≤ 0.783.

1. **Exact existence** (`hiprec.py`, `certify_template.py`, `certify.py`).
   - Gauss–Newton on all 171 contact equations converges quadratically to a residual of 1e-300, even though the system is over-determined (171 equations, 126 unknowns).
   - Reason: G2 is an *exact* rotated-FCC slab, matching the template to 7e-300. With G2 treated as a rigid slab, the system is square: 66 unknowns (G1 positions, G2 translation, L3) against 66 non-G2-internal contacts.
   - A Krawczyk inclusion holds in a box of radius 1e-60. So there is a unique exact solution with exact in-plane cell = CSL cell. G2-internal contacts are exact by FCC geometry.
   - Inserting FCC layers (exact step τ = ((Ra1 + Ra2)/3, h)) and gluing blocks preserve all relative geometry near each G1, which gives exact states for every (3,n) and every sequence.
   - **R1** (`cert_R1.py`): every non-contact pair has d² − 1 ≥ 2.1e-6. Checked for [3], [5], [6], [5,6], [6,5,5]; all local environments occur there.
2. **Positive self-stress for every sequence** (`cert_R2.py`, **R2**).
   - On (3,5), a self-stress exists with y ≥ 0.999998 that is also layer-compatible: forces on the layer 1→2 contacts equal those on the translated layer 2→3 contacts, and the one-layer virial tensor is isotropic.
   - Method: drop 5 rows that are redundant by structural identities, choose a basis, and solve the 192 × 192 interval system rigorously.
   - The two identities:
     - Σ(f_a − f_b) r_a = 0 follows from equilibrium of layer 2.
     - The xz/yz entries of the layer tensor equal h·traction, and the traction vanishes because the global virial is isotropic.
   - Copying layer 2 with its forces gives a positive self-stress for every (3,n), n ≥ 5. Gluing blocks is consistent because each G1 unit sees the same neighbourhood.
3. **No zero modes** (`transfer.py`, `piece.py`, `cert_R3.py`, **R3**).
   - The open piece (2 G2 layers + G1 + 2 G2 layers) has flex space exactly {translations, rotations about in-plane axes}, dimension 5. The interval rank certificate is a 148 × 148 regular submatrix. The 3-layer FCC window has the same property (64 × 64).
   - In a periodic glued packing every flex is locally such a motion. Overlapping windows (≥ 2 shared layers) force one global motion, dx = c + w·z with ε = −sym(w ẑᵀ). Periodicity in z gives w·H = 0, so the flex is trivial.
   - Together with the positive stress (y > 0, yᵀA′v = 0 ⇒ A′v = 0 ⇒ v = 0), this proves strict jamming.
   - Numerical cross-check: the period jump G_n = −2H_n·I₂ is exactly the rotation term.
4. **Saturation** (`cert_R4.py`, **R4**): fractional-grid maximum plus half the grid-cell diameter gives hole radius ≤ 0.7825 on (3,5) and ≤ 0.7777 on [5,6].
5. **Non-hyperuniformity (numerical).**
   - With blocks a = (3,5) and b = (3,6), mass/height is 8.2061 versus 8.2453.
   - Under a⁵b/ab ordering, Var_vert/R³ = 0.085, 0.062, 0.25, 0.41, 0.64 at R = 10, 30, 100, 300, 1000, consistent with growth like R^{0.67}.
   - TM, Fibonacci and periodic controls decay toward 0.
   - A rigorous proof would adapt the Lean Q2 / Laminate3D argument. That needs a horizontal bound for layers that are not planar (G1 is buckled); the generic `Stack` model assumes planar layers.
6. **Caveats.**
   - Interval arithmetic is mpmath `iv` (outward rounding). The proofs are computer-assisted, not formal.
   - "Strictly jammed" is certified for every periodic approximant. The infinite a⁵b/ab packing is a limit of these, and it carries a positive bounded self-stress and only trivial bounded flexes; whether that meets the definition for infinite packings depends on which definition is used.
   - Blocks with n = 3 or 4 are now covered too (§8).

**σ³(a) run** (blocks 3,5; 7504 spheres, 31416 contacts):
- No rattlers; hole 0.728.
- The sparse LP returned a non-optimal status (HiGHS numerical failure after about 2 h), so this run is inconclusive. It is superseded by the §6/§8 certificates, which cover n_k ≥ 3, including this run.

## 7. Infinite (aperiodic) stackings: strict jamming

**Setting.**
- (n_k)_{k∈ℤ} is any bi-infinite sequence with n_k ≥ 3 (n_k ≥ 5 using only §6; n_k ≥ 3 with §8); n_k may be unbounded.
- Λ is the glued packing: in-plane periodic with the exact CSL cell, infinite in z.
- Spheres are indexed by (cell orbit i, height). In-plane periodic motions are used throughout, the same convention as the periodic theorem (§6); "strict jamming" is always relative to a chosen periodicity.

**Definition (strict jamming, decaying version).** A first-order unjamming motion is a pair (ε, d) such that:
- ε is a symmetric 3×3 matrix with tr ε ≤ 0;
- d_i ∈ ℝ³ is an in-plane periodic displacement with d_i → 0 as |z_i| → ∞;
- every contact k = (i, j) with r_k = x_j − x_i satisfies r_k·(d_j − d_i + ε r_k) ≥ 0.

Λ is strictly jammed if every such motion is trivial (ε = 0, d ≡ 0).

*Remarks.*
- Requiring d_i → 0 is necessary. With d merely bounded, the motion d = δẑ·1[z > z₀], ε = 0 opens every contact across z₀ and closes none. It works for every packing, including FCC, so that definition would be empty.
- The definition contains the finite-support case (ε = 0, d of finite support), that is, collective jamming with all but finitely many orbits fixed.

**Theorem 7.1 (computer-assisted, via §6).** For every such sequence, Λ is a saturated packing and strictly jammed in the sense above.

*Proof.*

*Packing and saturation.* These are local properties. Every environment of radius ≤ 2 occurs in a certified periodic configuration (R1, R4).

*Stress.*
- Take the certified stress y of §6 (R2) on each block (3, n_k), extended to n_k layers by copying the middle layer.
- Assign each contact to a block. Block k owns G1_k internal contacts, G1_k–G2_k contacts, G2_k internal contacts, and G2_k(top)–G1_{k+1} contacts, exactly as in the periodic (3, n_k) state.
- Every sphere of Λ is then in equilibrium (R2 gluing). Each y_k lies in [c, C] with c ≥ 0.99999.
- The block virial S_k = Σ_{contacts of block k} y r rᵀ = p_k I is exactly isotropic. This holds by the ε-columns of A′ᵀy = 0 for (3,5), plus the isotropic copied layer. Moreover p_k ≥ p_min > 0.

*Window identity.* Let W be the union of blocks a..b. Summing y_k·(row_k·v) over contacts of W and using equilibrium of every sphere whose contacts all lie in W:

  Σ_{k∈W} y_k r_k·(d_j − d_i + ε r_k) = B_{a,b}(d) + (Σ_{k=a}^{b} p_k) tr ε.

Here B_{a,b} is a finite sum over the boundedly many spheres adjacent to the two cuts, so |B_{a,b}| ≤ C′ (max |d_i| over those spheres).

*Conclusion of step 1.* The left side is ≥ 0. Let a → −∞ and b → +∞; then B → 0 because d → 0 at infinity, while Σ p_k → ∞.
- If tr ε < 0, the right side tends to −∞, a contradiction. So tr ε = 0.
- Then 0 ≤ Σ_W (…) = B_{a,b} → 0, and every term is ≥ 0 with y_k ≥ c > 0. So every contact row vanishes: (ε, d) is a flex.

*Step 2 (rigidity).*
- By R3, the restriction of a flex to each interface piece (2 + 3 + 2 layers) and to each 3-layer FCC window is d = c + w z with ε = −sym(w ẑᵀ), w ∈ span(x̂, ŷ). That kernel is exactly 5-dimensional and contains no in-plane strain.
- ε is global, so w is the same on every window. Windows overlap in at least one full layer, so c agrees along the chain. Hence d = c + w z on all of Λ.
- d → 0 as z → ±∞ forces w = 0 and c = 0, so d ≡ 0 and ε = 0. ∎

*Corollary.* The a⁵b/ab block laminate (blocks (3,5) and (3,6)) is a saturated, strictly jammed, infinite packing. If its vertical variance indeed grows like R^{3+0.67} (numerics, §6.5), it is a counterexample to the Torquato–Stillinger conjecture.


## 8. Extension to thin slabs: n_k ≥ 3

1. **Joint stress (R2b, `stress_joint.py`, `cert_R2b.py`).**
   - Blocks (3,3), (3,4) and (3,5) have 171, 213 and 255 contacts. In all three, the 66 contacts touching G1 correspond one to one: same sphere roles, same r.
   - A joint positive self-stress exists in which these 66 forces are *identical* across the three block types, and (3,5) is layer-compatible and isotropic as in R2.
   - Rigorous check: after substituting the shared variables there are 474 equations in 510 unknowns, of rank 341. All 133 dropped rows are exact identities:
     - (a) 120: G1 balance rows of blocks 3 and 4 are identical to those of block 5.
     - (b) 6: the sum of all balances in a periodic packing vanishes, which fixes one G2 sphere per block for blocks 3 and 4.
     - (c) 3: layer-2 equilibrium for the matching rows, as in R2.
     - (d) 4: ε_xz and ε_yz rows of blocks 3 and 4. Here Σ y r_a r_z = H·(traction across a horizontal cut). Equilibrium makes the traction independent of the cut, and a cut just below G1 crosses only shared contacts, so every block imposes the same condition.
   - The 341 × 341 interval Krawczyk solve succeeds, with min y ≥ 0.998.
   - Note: the self-stress is very heterogeneous (max/min ≈ 6·10⁶ at an LP vertex). With y ≥ 1 HiGHS reports "unknown"; y ≥ 10⁻³ (equivalent by homogeneity) solves.
2. **Gluing.**
   - Each G1 sphere sees only shared forces, and each G2 sphere sees its own block's forces plus shared forces, so every sequence over {3, 4, 5, …} is in equilibrium.
   - Each block's virial is isotropic: diag and xy rows are kept, and xz/yz follow from (d).
3. **Rigidity (R3).**
   - Every interface piece has the same geometry for all n. For n = 3 consecutive pieces share slab layer 1; for n = 4 the FCC window (layers 1–3) bridges them.
   - Since ε, and hence w, is global, overlap in a single layer is enough to make the translations c agree.
4. **R1/R4.**
   - The cyclic sequence [3,3,4,4,5,5,3,5,4,3] contains every ordered adjacent pair from {3,4,5}; blocks with n ≥ 6 are locally identical to n = 5.
   - R1: 483 spheres, 2088 contacts (= Σ(171 + 42(n−3))), non-contact d² − 1 ≥ 2.1e-6.
   - R4: hole radius ≤ 0.784.
   - Fix made along the way: pair enumeration now uses an LLL-reduced basis, and image coefficients are mapped back to the original basis. Before the fix, very skewed cells could miss images. The old runs found the same contact counts; all certificates were rerun after the fix.

**Result.** §6 and §7 hold for every block sequence with n_k ≥ 3, finite periodic or bi-infinite. They cover the whole SLP-found family, including the σ³(a) blocks (3, 5).

## 9. Towards a rigorous non-hyperuniformity proof (item 1)

**Observation.** The Lean proofs for a⁵b/ab (`Laminate3D`) and aaab/ab (`Q2`) do *not* fundamentally need eigen-lengths.
- **Vertical part.** Use aligned windows: R = (4L_a + L_b)/2, W₁ = [L_a + R, 2L_a + R], W₂ = W₁ + L_a, where L_x = |σ^K(x)|.
  - Every kernel breakpoint lies on a level-K supertile boundary of σ^{K+2}(a). This is purely combinatorial and holds for any tile lengths.
  - On each such supertile the kernel H_{W₂} − H_{W₁} is a cubic polynomial, so the window difference D_K is an exact polynomial in supertile moments.
  - Those moments obey linear recursions for arbitrary block heights and arbitrary internal plane lists.
- **Horizontal part.** `Q2` controls in-plane errors per plane with Kendall's bound O(ρ), not with the large sieve.
  - In the Σ7 packing every sphere orbit (one sphere per CSL cell) is a translate of the CSL lattice inside one horizontal plane, so the per-plane bound applies.
  - Separation of planes is not needed, only a bound on the number of planes per unit height.

**Numerics (`experiments/window_general.py`, `window_dep.py`).**

D_K / (λ₂^K λ₁^{3K}) converges, with λ₁,₂ = 3 ± √5:

| case | limit |
|---|---|
| Lean eigen-length case | 57 + 25√5 = 112.90 (reproduced) |
| ℓ_a = 1.3, ℓ_b = 1, unit masses | 1.2346 |
| Σ7 blocks a = (3,5), b = (3,6) | about 265.6 (265.27 at K = 4, increasing) |

The limit C:
- does not depend on where planes sit inside a block (moving them changes C only at order 3e-6 at K = 5, and the change decays);
- scales like ℓ³;
- is proportional to (m_a ℓ_b − m_b ℓ_a).

The fit, which is exact in the eigen case, is

  **C = −(17 + 8√5)/20 · (ℓ_a + (√5 − 2) ℓ_b)² · (m_a ℓ_b − m_b ℓ_a).**

For ℓ_a, ℓ_b > 0 the factor (ℓ_a + (√5 − 2) ℓ_b)² is positive, so C ≠ 0 ⇔ the two block types have different mass per height.
- Σ7 blocks: m_a ℓ_b − m_b ℓ_a = 56·7.640679 − 63·6.824183 = −2.0455, giving C ≈ 265.6.

**Conjectured theorem (generic block laminate).**
- Setting: an a⁵b/ab stacking of two block types with heights ℓ_a, ℓ_b > 0 and finitely many lattice-translate planes per block.
- Claim: if m_a ℓ_b ≠ m_b ℓ_a, the stacking is not hyperuniform in 3D.
- Mechanism: the vertical window difference grows like λ₂^K λ₁^{3K}, so Var ≳ R^{4 + 2β} with 4 + 2β = 3.67 > 3. The horizontal part is O(R³) by per-plane Kendall.
- Applied to the Σ7 blocks, this would make the certified jammed packing of §§6–8 a counterexample to the Torquato–Stillinger conjecture.

**Remaining steps.**
1. Exact closed form of D_K for generic (ℓ, m, offsets).
   - Ansatz: each supertile moment is a combination of λ₁^{aK} λ₂^{bK}. Prove it by induction (sympy), then read off the leading term (the formula above) and bound the rest.
   - Independence from internal offsets: in the limit, Σ_blocks φ′·(dipole) cancels because ∫φ′ = 0. The error is about (bounded discrepancy) × R² ~ λ₁^{2K}, which is ≪ λ₂^K λ₁^{3K} since λ₁λ₂ = 4 > 1.
2. Lean: parametrise `Laminate3D` (Subst / FixedPoint / Window / Vertical / Model / Main) by block data. Model generalisation: planes = lattice translates with bounded multiplicity, using per-plane `kendall_crystal`.

## 10. Rigorous non-hyperuniformity of generic a⁵b/ab block laminates (paper proof; computer algebra for one identity)

**Setting.**
- σ: a ↦ a⁵b, b ↦ ab, with λ₁,₂ = 3 ± √5 and β = ln λ₂ / ln λ₁ ≈ −0.163.
- Block x ∈ {a, b} has height ℓ_x > 0 and finitely many horizontal planes at offsets in [0, ℓ_x).
- Each plane is a translate of a fixed 2D lattice Γ (covolume A), carrying one point per cell.
- m_x = number of planes in block x. Write m_j(x) = Σ_planes offset^j for j = 0..3, so m_0(x) = m_x.
- The packing Λ stacks blocks along a bi-infinite sequence that contains the one-sided fixed point u = σ^∞(a) (mirrored on the negative side, as in Lean).

**Theorem 10.1.** If ℓ_a m_b ≠ ℓ_b m_a, then Λ is not hyperuniform in ℝ³. Along R_K = (4|σ^K a| + |σ^K b|)/2 one has Var(R_K) ≥ c R_K^{4+2β} with 4 + 2β ≈ 3.67.

**Step A (exact window identity; `experiments/symbolic_window.py`).**
- Write X = λ₁^K and Y = λ₂^K, and let L_K(x) = |σ^K x| and μ_{j,K}(x) be the plane moments of the supertile σ^K(x).
- These quantities satisfy linear recursions whose sources involve products of lower moments with lengths.
- There are no resonances: λ₁^a λ₂^b = 4^b λ₁^{a−b} never equals λ₁ or λ₂ for a + b ≥ 2.
- Hence each quantity is a polynomial in X and Y of degree ≤ j + 1. sympy solves for it by coefficient matching and *verifies the recursion and the initial values as exact identities* in ℚ(√5)[ℓ, m].
- Windows: R = (4L_a + L_b)/2, W₁ = [L_a + R, 2L_a + R], W₂ = W₁ + L_a, with L_x = L_K(x).
- Every breakpoint of H_{W₂} − H_{W₁} lies on a level-K supertile boundary of σ^{K+2}(a), namely L_a, 2L_a, 3L_a, 5L_a + L_b, 6L_a + L_b, 7L_a + L_b. Which piece applies on each supertile is therefore fixed combinatorially, for all K and all positive lengths.
- The plane sum D_K = Σ_planes (H_{W₂} − H_{W₁})(t) is then exactly

  D_K = C·X³Y + c₂₂ X²Y² + c₂₁ X²Y + c₁₃ XY³ + c₁₂ XY²,

  C = (17 + 8√5)/20 · (ℓ_a + (√5 − 2) ℓ_b)² · (ℓ_a m_b − ℓ_b m_a).

- The X⁴ and X³ coefficients vanish identically. C depends only on ℓ and m_0; the lower coefficients involve m_1, m_2, m_3.
- Since X³Y = (λ₁³λ₂)^K ≈ 109.7^K dominates X²Y = (4λ₁)^K ≈ 20.9^K, X²Y² = 16^K and the others, D_K = C λ₁^{3K} λ₂^K (1 + O(0.19^K)).
- Cross-check (`symbolic_check.py`): with the actual Σ7 block moments the symbolic formula matches the direct plane sum to 1e-13 for K = 0..3, and C = 265.617.

**Step B (vertical lower bound; same argument as `Laminate3D/Vertical.lean`).**
- Let V(y) = κ Σ_n (R² − (z_n − y)²)₊ − ρ̄ (4/3)πR³, where κ = π/A. This is the u-averaged ball-count deviation.
- Every level-(K+3) supertile begins with σ^K(σ²a), because σ³(a) and σ³(b) both start with σ²(a). Its windows I₁, I₂ have equal length L_a, so ∫_{I₂}V − ∫_{I₁}V = κ D_K: the density term cancels.
- Cauchy–Schwarz gives ∫_{I₁∪I₂} V² ≥ κ² D_K² / (2L_a).
- These supertiles occur with spacing ≤ max_x L_{K+3}(x). Hence lim inf_M (1/2M) ∫_{−M}^{M} V² ≥ κ² D_K² / (2 L_a · max L_{K+3}) ≳ λ₁^{4K} λ₂^{2K} ≍ R_K^{4+2β}.

**Step C (horizontal part; per-plane Kendall, as `Q2`).**
- N(u, y) − κΣ_n(…) = Σ_n e_n(u, y), where e_n is the lattice-point discrepancy of a disk of radius ρ_n ≤ R in the translate Γ + s_n.
- Kendall (`kendall_crystal`, translation-invariant): ∫_{cell} e_n² du ≤ c ρ_n ≤ cR.
- The planes meeting the ball number at most c′R. Bound: spheres of diameter 1 are disjoint and each plane has one sphere per cell, so there are at most about 2A/(π/6) + 1 planes per unit height.
- By Cauchy–Schwarz, ∫(Σ_n e_n)² ≤ c′R · Σ_n ∫ e_n² = O(R³).

**Step D.** Var ≥ (√avg V² − √avg(Σe)²)² ≥ c R_K^{4+2β} − O(R_K^{3.5}), so Var(R_K)/R_K³ → ∞. ∎

**Application.**
- Σ7 blocks a = (3,5), b = (3,6): m = 56, 63 (sphere orbits per CSL cell); ℓ = 6.824183…, 7.640679… (certified to 1e-40).
- ℓ_a m_b − ℓ_b m_a = 2.0455 ≠ 0, so C = 265.6 > 0.
- Each sphere orbit is a translate of the CSL lattice in one plane, so the setting applies.
- Combined with §§6–8 (exact, strictly jammed, saturated), **the a⁵b/ab Σ7-twist block laminate is a saturated, strictly jammed, non-hyperuniform packing**, a counterexample to the Torquato–Stillinger conjecture.
- Status: computer-assisted (interval arithmetic for the geometry and jamming, exact computer algebra for D_K) plus a paper argument. Not formalized in Lean.

**Caveats.**
- Step B/C constants are written out only at the level of the Lean template. A Lean version would parametrise `Laminate3D/*` by (ℓ, m_j) and generalise `Model` to lattice-translate planes with bounded multiplicity.
- The definitions of strict jamming (§7) and hyperuniformity (box-averaged variance, as in the Lean `IsHyperuniform3`) must be matched to Torquato–Stillinger's statement before claiming a counterexample in print.
