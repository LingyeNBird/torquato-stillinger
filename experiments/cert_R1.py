from certify_all import *
for ns in [[3], [5], [6], [5, 6], [6, 5, 5], [3, 3, 4, 4, 5, 5, 3, 5, 4, 3]]:
    t = time.time(); P, L, lab = block_seq(ns); C, gap = contacts_and_gap(P, L)
    print(f"blocks {ns}: spheres {len(P)}, exact contacts {len(C)}, non-contact pairs: min d^2-1 >= {mp.nstr(mp.mpf(gap), 4)}  ({time.time()-t:.0f}s)", flush=True)
