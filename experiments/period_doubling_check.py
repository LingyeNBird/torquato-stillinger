"""Period doubling (a->ab, b->aa, λ2=-1): check σ² ≍ R² and the paired-window gap mechanism.

ω_n = b iff v2(n+1) is odd. For n* with n*+1 = 2^K(4m+1), the block n*+2^K has the opposite
letter and all other blocks within 2^(K-1) of n* agree with their 2^K-shift. Then
A(y) - A(y + D0) ≈ ±(ψ_b - ψ_a)·G(Y_{n*} - y).
"""
import sys, math
import numpy as np
sys.path.insert(0, "experiments")
from variance_scan import rows_for, L

def v2(m):
    c = 0
    while m % 2 == 0:
        m //= 2; c += 1
    return c

N = 1 << 20
omega = [v2(n + 1) % 2 == 1 for n in range(N)]
ys, offs, ymax = rows_for(omega)
rho = len(ys) / ymax
# block bases
hA = 2 * ((6 - 1) * math.sqrt(3) / (2 * math.sqrt(7)) + (math.sqrt(6) / math.sqrt(7) - math.sqrt(3) / (2 * math.sqrt(7))))
hB = 2 * ((9 - 1) * math.sqrt(3) / (2 * math.sqrt(7)) + (math.sqrt(6) / math.sqrt(7) - math.sqrt(3) / (2 * math.sqrt(7))))
Y = np.concatenate([[0.0], np.cumsum([hB if b else hA for b in omega])])
lam = rho
dpsi = 6 - lam * (hB - hA)
print(f"lambda_bar={lam:.4f}  psi_b - psi_a = {dpsi:.4f}")

def A(y, R):
    lo = np.searchsorted(ys, y - R); hi = np.searchsorted(ys, y + R, side="right")
    return 2 / L * np.sqrt(np.maximum(R * R - (ys[lo:hi] - y) ** 2, 0)).sum() - rho * math.pi * R * R / L

for K in [8, 10, 12]:
    R = 2 ** K * 5.1 / 8
    gaps = []
    for m in range(3, 12):
        ns = (2 ** K) * (4 * m + 1) - 1
        D0 = Y[ns + 2 ** K] - Y[ns]
        for z in np.linspace(-R / 2, R / 2, 5):
            y = Y[ns] - z
            pred = (1 if omega[ns + 2 ** K] else -1) * 0  # sign bookkeeping below
            d = A(y, R) - A(y + D0, R)
            G = 2 / L * math.sqrt(R * R - z * z)
            sgn = (1 if omega[ns] else -1)
            gaps.append(d / (sgn * dpsi * G))
    print(f"K={K} R={R:.0f}: ratio gap/prediction  min={min(gaps):.3f} max={max(gaps):.3f}")
