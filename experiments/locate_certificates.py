"""Locate centre y0 (relative to word start) for the r=60 certificates found by certificate_pick.py."""
import math, numpy as np
s17=math.sqrt(17); l1=(1+s17)/2
s2,s3,s7=math.sqrt(2),math.sqrt(3),math.sqrt(7)
h={"a":s3/s7*(4+2*s2),"b":s3/s7*(7+2*s2)}
l2=(1-s17)/2
B=(h["a"]-l1*h["b"])/(l2-l1); A=h["b"]-B; p={"a":A*l1,"b":A}
lam=(12*l1+18*4)/(h["a"]*l1+h["b"]*4); psi={x:{"a":12,"b":18}[x]-lam*h[x] for x in "ab"}
def S(word,y,r):
    pos=0;t=0
    for ch in word:
        pos+=p[ch]; v=(y-pos)/r
        if abs(v)<1: t+=math.sqrt(1-v*v)*psi[ch]
    return t
for word,sign in [("aabbbbabbbbabbbbabbbbabbbbaa",1),("bbbaaaaabbbbaaaaabbbb",-1)]:
    L=sum(p[c] for c in word); r=60
    ys=np.arange(0,L,0.01); vals=[sign*S(word,y,r) for y in ys]
    i=int(np.argmax(vals)); print(word,sign,"len",round(L,3),"y0",round(ys[i],2),"S",round(vals[i],4))
