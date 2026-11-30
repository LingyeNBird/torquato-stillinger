"""Horizontal part: per-pair terms sum in absolute value to ~R^{3/2}, but cancel across partner rows to ~R."""
import sys, math
import numpy as np
sys.path.insert(0, "experiments")
from variance_scan import rows_for, seq_named, L
rng=np.random.default_rng(0)
def kap(t):
    u=t-np.floor(t); return (u*u-u+1/6)/2
for name in ["fibonacci","periodic","random"]:
    try: omega=seq_named(name,60000,rng)
    except Exception as e: print(name,e); continue
    ys,offs,ymax=rows_for(omega)
    out=[]
    for R in [50,100,200,400,800]:
        tots_abs=[];tots=[];sumtype=[];sumtype_abs=[]
        for trial in range(6):
            r=rng.integers(len(ys)//4,3*len(ys)//4)
            yr,ar=ys[r],offs[r]
            near=np.where(np.abs(ys-yr)<2*R)[0]
            S=0;Sa=0;T=0;Ta=0
            for rp in near:
                lo=max(yr,ys[rp])-R; hi=min(yr,ys[rp])+R
                if hi<=lo: continue
                x2=np.linspace(lo,hi,4000)
                wr=np.sqrt(np.maximum(R*R-(yr-x2)**2,0))/L
                wp=np.sqrt(np.maximum(R*R-(ys[rp]-x2)**2,0))/L
                da=(ar-offs[rp])/L
                dif=kap(wr-wp-da)+kap(wr-wp+da)
                sm=-kap(wr+wp-da)-kap(wr+wp+da)
                dx=x2[1]-x2[0]
                I=np.trapezoid(dif+sm,dx=dx); Is=np.trapezoid(sm,dx=dx)
                S+=I;Sa+=abs(I);T+=Is;Ta+=abs(Is)
            tots.append(S);tots_abs.append(Sa);sumtype.append(T);sumtype_abs.append(Ta)
        out.append((R,np.mean(np.abs(tots)),np.mean(tots_abs),np.mean(np.abs(sumtype)),np.mean(sumtype_abs)))
    print(name)
    for R,a,b,c,d in out: print(f"  R={R:4d} |Σ_r'|={a:9.1f} Σ|.|={b:10.1f}  sum-type |Σ|={c:9.1f} Σ|.|={d:10.1f}",flush=True)
