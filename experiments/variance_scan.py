"""Numerical number-variance scan for Sigma7Packing ω (exact geometry from Geometry.lean).

For a slab sequence ω (one-sided, n = 0, 1, 2, ...), we sample window centres (x, y)
uniformly in [0, L) × [R, Y_max - R] and compute the exact disk count N((x, y), R).
Because every row is a 1D lattice of period L, the count per row is closed-form.

Prediction (heuristic): if the A/B symbol discrepancy grows like n^β, then
    σ²(R) ~ R^(2 + 2β)            (β > 0: non-hyperuniform)
    i.i.d. Bernoulli: β = 1/2  →  R^3
    substitution: β = ln|λ₂| / ln λ₁ (if |λ₂| > 1); bounded discrepancy if |λ₂| < 1 (Pisot).
"""

import argparse
import json
import math
import sys

import numpy as np

S2, S3, S6, S7 = (math.sqrt(k) for k in (2, 3, 6, 7))
L = S7
DX1 = -5 / (2 * S7)
DY1 = S3 / (2 * S7)
SY = S6 / S7 - DY1


def block_h(b):
    return 9 if b else 6


def slab_span(H):
    return (H - 1) * DY1 + SY


def rows_for(omega):
    """Return arrays (y, a) of row heights and horizontal offsets (one site per period L)."""
    ys, offs = [], []
    base = 0.0
    for b in omega:
        H = block_h(b)
        span = slab_span(H)
        for k in range(H):  # U slab
            ys.append(base + k * DY1)
            offs.append(k * DX1)
        for k in range(H):  # D slab
            ys.append(base + span + k * DY1)
            offs.append((H - 1) * DX1 + L / 2 - k * DX1)
        base += 2 * span
    return np.array(ys), np.mod(np.array(offs), L), base


def counts(ys, offs, xs, yc, R):
    """Exact N((x, y), R) for arrays of centres."""
    out = np.empty(len(xs), dtype=np.int64)
    lo = np.searchsorted(ys, yc - R, side="left")
    hi = np.searchsorted(ys, yc + R, side="right")
    for i in range(len(xs)):
        yr = ys[lo[i]:hi[i]]
        a = offs[lo[i]:hi[i]]
        c = np.sqrt(np.maximum(R * R - (yc[i] - yr) ** 2, 0.0))
        n = np.floor((xs[i] - a + c) / L) - np.ceil((xs[i] - a - c) / L) + 1
        out[i] = int(n.sum())
    return out


# ---------- sequences ----------

def substitution(rules, n, start="a"):
    w = start
    while len(w) < n:
        w = "".join(rules[ch] for ch in w)
    return [ch == "b" for ch in w[:n]]


def seq_named(name, n, rng):
    if name == "periodic":
        return [bool(i % 2) for i in range(n)]
    if name == "iid":
        return list(rng.integers(0, 2, n).astype(bool))
    if name == "fibonacci":          # λ = φ, -1/φ  (Pisot)
        return substitution({"a": "ab", "b": "a"}, n)
    if name == "thue_morse":         # λ = 2, 0     (Pisot, singular spectrum)
        return substitution({"a": "ab", "b": "ba"}, n)
    if name == "abb_aab":            # λ = 3, -1    (borderline |λ2| = 1)
        return substitution({"a": "abb", "b": "aab"}, n)
    if name == "abbb_a":             # λ ≈ 2.303, -1.303 (non-Pisot, β ≈ 0.318)
        return substitution({"a": "abbb", "b": "a"}, n)
    if name == "abbbb_a":            # λ ≈ 2.562, -1.562 (non-Pisot, β ≈ 0.474)
        return substitution({"a": "abbbb", "b": "a"}, n)
    raise ValueError(name)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seqs", default="periodic,fibonacci,thue_morse,abb_aab,abbb_a,abbbb_a,iid")
    ap.add_argument("--nblocks", type=int, default=200000)
    ap.add_argument("--samples", type=int, default=4000)
    ap.add_argument("--radii", default="25,50,100,200,400,800")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", default="")
    args = ap.parse_args()
    radii = [float(r) for r in args.radii.split(",")]
    rng = np.random.default_rng(args.seed)
    results = {}
    for name in args.seqs.split(","):
        omega = seq_named(name, args.nblocks, rng)
        ys, offs, ymax = rows_for(omega)
        res = []
        for R in radii:
            xs = rng.uniform(0, L, args.samples)
            yc = rng.uniform(R, ymax - R, args.samples)
            N = counts(ys, offs, xs, yc, R).astype(float)
            res.append((R, N.var(ddof=1), N.mean()))
        lr = np.log([r for r, _, _ in res])
        lv = np.log([v for _, v, _ in res])
        slope_all = np.polyfit(lr, lv, 1)[0]
        slope_tail = np.polyfit(lr[-3:], lv[-3:], 1)[0]
        results[name] = {"data": res, "slope_all": slope_all, "slope_tail": slope_tail}
        print(f"{name:12s} slope(all)={slope_all:5.2f} slope(last3)={slope_tail:5.2f}  "
              + "  ".join(f"R={r:g}:σ²/R²={v / r**2:.3g}" for r, v, _ in res), flush=True)
    if args.out:
        with open(args.out, "w") as f:
            json.dump(results, f, indent=1)


if __name__ == "__main__":
    sys.exit(main())
