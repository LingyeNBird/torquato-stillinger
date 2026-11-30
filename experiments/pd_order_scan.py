"""Period doubling: rms(A)/R and sup|A|/R stay bounded (σ² ≍ R², no logarithm)."""
import sys, math
import numpy as np
sys.path.insert(0, "experiments")
from variance_scan import rows_for, L
def v2(m):
    c=0
    while m%2==0: m//=2; c+=1
    return c
N=1<<21
omega=[v2(n+1)%2==1 for n in range(N)]
ys,offs,ymax=rows_for(omega); rho=len(ys)/ymax
rng=np.random.default_rng(1)
for R in [50*2**(k/2) for k in range(0,15)]:
    ns=2000; yc=rng.uniform(R,ymax-R,ns)
    lo=np.searchsorted(ys,yc-R); hi=np.searchsorted(ys,yc+R,side="right")
    S=np.array([np.sqrt(np.maximum(R*R-(ys[lo[i]:hi[i]]-yc[i])**2,0)).sum() for i in range(ns)])
    A=2/L*S-rho*math.pi*R*R/L
    print(f"R={R:9.0f} rms/R={np.sqrt(np.mean(A**2))/R:.4f} sup/R={np.max(np.abs(A))/R:.4f}",flush=True)
