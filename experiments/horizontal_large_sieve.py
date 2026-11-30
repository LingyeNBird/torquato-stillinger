import numpy as np
rng=np.random.default_rng(1)
L=1.0
def horiz_ms(R, gaps, offs, M=None, nx=400, ny=4000):
    # rows at heights y_n (cumsum gaps, centred), offsets x0_n; E(x,y)= sum_n [lattice count in |x-x0-m|<=h_n] - 2h_n/L
    y=np.cumsum(gaps); y-=y.mean()
    if M is None: M=0.3*(y.max()-y.min())/2
    xs=(np.arange(nx)+0.5)/nx*L
    ys=np.linspace(-M,M,ny)
    tot=0.0
    for yy in ys:
        d=y-yy; sel=np.abs(d)<=R
        h=np.sqrt(R*R-d[sel]**2); x0=offs[sel]
        u=xs[:,None]-x0[None,:]
        cnt=np.floor((u+h)/L)-np.ceil((u-h)/L)+1
        E=(cnt-2*h/L).sum(axis=1)
        tot+=np.mean(E**2)
    return tot/ny
for name in ["periodic","random"]:
    for R in [10,20,40,80,160]:
        n=int(40*R+2000)
        if name=="periodic": gaps=np.tile([1.0,1.7],n//2); offs=np.tile([0.0,0.5],n//2)
        else: gaps=rng.choice([1.0,1.7],n); offs=rng.random(n)
        v=horiz_ms(R,gaps,offs)
        print(name,R,round(v,3),round(v/R,4))
