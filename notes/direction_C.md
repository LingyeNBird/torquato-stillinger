# Direction C: 3D saturated strictly jammed laminates (numerical) + dimension-uniform heuristic

Status (2026-11-30): **numerical candidate found**. Not formalized and not certified exactly.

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

## 4. Open issues before this counts as a result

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
