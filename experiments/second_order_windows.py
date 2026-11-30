"""Growth of second-order window sums Σ(S - S̄): bounded (TM, periodic), ~log ℓ (det ±1), ~ℓ^α (|det| > 1)."""
import numpy as np
def sub(rules, n, start="a"):
    w=start
    while len(w)<n: w="".join(rules[c] for c in w)
    return w[:n]
N=1<<21
seqs={"fib":sub({"a":"ab","b":"a"},N),"tm":sub({"a":"ab","b":"ba"},N),
      "aaab/ab":sub({"a":"aaab","b":"ab"},N),"aab/ab(det1)":sub({"a":"aab","b":"ab"},N),
      "per":("aab"*(N//3+1))[:N]}
for name,w in seqs.items():
    x=np.frombuffer(w.encode(),dtype=np.uint8)==ord("b")
    f=x.mean(); psi=x-f            # any letter function, mean zero
    S=np.concatenate([[0],np.cumsum(psi)]); n=np.arange(len(S)); S=S-np.polyval(np.polyfit(n,S,1),n)
    T=np.concatenate([[0],np.cumsum(S)])
    out=[]
    for l in [2**k for k in range(4,19,2)]:
        d=T[l:]-T[:-l]; out.append(f"{l}:{np.abs(d).max():.1f}")
    print(f"{name:13s} sup|S|={np.abs(S).max():.2f}  sup window Σ(S-S̄):", " ".join(out))
