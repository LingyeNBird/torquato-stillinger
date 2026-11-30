"""3D candidate: FCC {111} grains with Σ7 twist boundaries (rotation cos θ = 13/14), periodic stacking.
Search the in-plane shift at each interface for the densest contact, then test strict jamming."""
import numpy as np, itertools, sys
from jam3d import jam_test, max_hole, contacts

s3 = np.sqrt(3); h = np.sqrt(2 / 3)
a1 = np.array([1.0, 0]); a2 = np.array([0.5, s3 / 2])
b1 = a1 + 2 * a2; b2 = np.array([[0.5, -s3 / 2], [s3 / 2, 0.5]]) @ b1   # rotate b1 by 60°
Bc = np.array([b1, b2])                                                 # CSL cell (rows)
th = np.arccos(13 / 14); Rth = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
offs = [np.zeros(2), (a1 + a2) / 3, 2 * (a1 + a2) / 3]                  # A, B, C

def layer(offset, rot=False):
    """7 points of (rotated) triangular lattice + offset, reduced to the CSL cell."""
    inv = np.linalg.inv(Bc); pts = []
    for i, j in itertools.product(range(-6, 7), repeat=2):
        p = i * a1 + j * a2 + offset
        if rot: p = Rth @ (i * a1 + j * a2) + Rth @ offset
        f = p @ inv; f -= np.floor(f + 1e-9)
        q = f @ Bc
        if not any(np.linalg.norm(q - r) < 1e-6 for r in pts): pts.append(q)
    assert len(pts) == 7, len(pts)
    return np.array(pts)

def min_gap(P, Q):
    """smallest vertical gap so that every pair (P below, Q above) is at distance >= 1 (periodic in-plane)."""
    inv = np.linalg.inv(Bc); g = 0
    for p in P:
        for q in Q:
            d = q - p; f = d @ inv; f -= np.round(f)
            for n in itertools.product([-1, 0, 1], repeat=2):
                dd = (f + np.array(n)) @ Bc; r2 = dd @ dd
                if r2 < 1: g = max(g, np.sqrt(1 - r2))
    return g

def build(N1, N2, grid=24, verbose=True):
    G1 = [layer(offs[k % 3]) for k in range(N1)]
    G2 = [layer(offs[k % 3], rot=True) for k in range(N2)]
    # interface 1: top of G1 -> bottom of G2, shift s
    best = (9, None)
    for u, v in itertools.product(range(grid), repeat=2):
        s = (u / grid) * b1 + (v / grid) * b2
        g = max(min_gap(G1[-1], G2[0] + s), min_gap(G1[-2], G2[0] + s) - h, min_gap(G1[-1], G2[1] + s) - h)
        if g < best[0]: best = (g, s)
    g1, s1 = best
    G2 = [P + s1 for P in G2]
    # interface 2: top of G2 -> bottom of G1 (next period), shift c
    best = (9, None)
    for u, v in itertools.product(range(grid), repeat=2):
        c = (u / grid) * b1 + (v / grid) * b2
        g = max(min_gap(G2[-1], G1[0] + c), min_gap(G2[-2], G1[0] + c) - h, min_gap(G2[-1], G1[1] + c) - h)
        if g < best[0]: best = (g, c)
    g2, c2 = best
    X = []; z = 0
    for P in G1:
        X += [np.array([p[0], p[1], z]) for p in P]; z += h
    z += g1 - h
    for P in G2:
        X += [np.array([p[0], p[1], z]) for p in P]; z += h
    H = z - h + g2
    L = np.array([[b1[0], b1[1], 0], [b2[0], b2[1], 0], [c2[0], c2[1], H]])
    if verbose: print(f"N1={N1} N2={N2} gaps g1={g1:.4f} g2={g2:.4f} (h={h:.4f})")
    return np.array(X), L

if __name__ == "__main__":
    for N1, N2 in [(3, 3), (4, 5), (6, 6)]:
        X, L = build(N1, N2)
        dens = len(X) * np.pi / 6 / abs(np.linalg.det(L))
        try:
            w, nc, deg = jam_test(X, L)
            print("  density", round(dens, 5), "(fcc 0.74048) contacts", nc, "min deg", deg.min(),
                  "max motion", round(w, 5), "hole", round(max_hole(X, L), 4))
        except ValueError as e:
            print("  overlap", e)
