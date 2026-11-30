import numpy as np, sys, time
from glue import glue
import fastjam as F
sig = {"a": "aaaaab", "b": "ab"}           # a^5 b / a b  (formalized: Laminate3D, not hyperuniform)
na, nb = int(sys.argv[1]), int(sys.argv[2]); k = int(sys.argv[3])
w = "a"
for _ in range(k): w = "".join(sig[c] for c in w)
seq = [na if c == "a" else nb for c in w]
X, L = glue(seq); t0 = time.time()
keep, C = F.rattlers(X, L, 1e-7)
print(f"word len {len(w)} spheres {len(X)} backbone {len(keep)} contacts {len(C)}", flush=True)
w_ = F.jam_test(X[keep], L, C) if len(keep) == len(X) else "rattlers"
print("max motion", w_, "hole", round(F.max_hole(X, L), 4), "time", round(time.time() - t0), flush=True)
