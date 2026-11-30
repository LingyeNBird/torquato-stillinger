"""Generate the tail of `window_diff` in Laminate3DQ2/Window.lean (a ↦ aaab, b ↦ ab): tile-by-tile
evaluation and the final linear_combination over Q(√2)."""
import sympy as sp
src=open("scripts/gen/gen_closed_q2.py").read().split("out=[]")[0]
ns={}; exec(src,ns)
cf=ns["cf"]; s,X,Y=ns["s"],ns["X"],ns["Y"]; red=ns["red"]; lean_poly=ns["lean_poly"]
S=sp.symbols("S")
la=1+s; R0=(3*la+1)/2; lo1=R0; lo2=la+R0; rho=sp.Rational(1,2)
R=X*R0; l1=S+X*lo1; l2=S+X*lo2; w=X*la
Fz=lambda z: R**2*z-z**3/3
def pcoef(piece,l,st):
    d=l-st; e=l+w-st
    if piece=="P1": return [Fz(R)-Fz(d), R**2-d**2, d, sp.Rational(-1,3)]
    if piece=="P2": return [Fz(e)-Fz(d), e**2-d**2, -(e-d), 0]
    if piece=="P3": return [Fz(e)-Fz(-R), e**2-R**2, -e, sp.Rational(1,3)]
    return [0,0,0,0]
def lpc(piece,l,st):
    d=f"({l} - ({st}))"; e=f"({l} + X * laP - ({st}))"
    if piece=="P1": return [f"(Fz R R - Fz R {d})", f"(R ^ 2 - {d} ^ 2)", d, "(-1 / 3 : ℝ)"]
    if piece=="P2": return [f"(Fz R {e} - Fz R {d})", f"({e} ^ 2 - {d} ^ 2)", f"(-({e} - {d}))", "(0 : ℝ)"]
    if piece=="P3": return [f"(Fz R {e} - Fz R (-R))", f"({e} ^ 2 - R ^ 2)", f"(-{e})", "(1 / 3 : ℝ)"]
    return ["(0 : ℝ)"]*4
letters=["a","a","a","b","a","a"]
starts_l=["S"]
for x in letters: starts_l.append(starts_l[-1]+(" + X * laP" if x=="a" else " + X * 1"))
st_s=[S]
for x in letters: st_s.append(st_s[-1]+(w if x=="a" else X))
pieces=[("ZL","P1"),("P1","P2"),("P2","P2"),("P2","P2"),("P2","P3"),("P3","ZR")]
def app(piece,win):
    if piece=="ZL": return f"Hpw_left hR0 hW{win} hW{win}' (by linarith)"
    if piece=="ZR": return f"Hpw_right hR0 hW{win} hW{win}' (by linarith)"
    return f"Hpw_{piece} hR0 hW{win} hW{win}' (by linarith) (by linarith)"
out=[]
out.append("  have hg : ∀ t, gDiff K S t = Hpw R l2 (l2 + X * laP) t - Hpw R l1 (l1 + X * laP) t := fun t => rfl")
for k in range(6):
    stl=starts_l[k]; x=letters[k]; w2,w1=pieces[k]
    word="subPN K [false]" if x=="a" else "subPN K [true]"
    c2=lpc(w2,"l2",stl); c1=lpc(w1,"l1",stl)
    cs=[f"({c2[j]} - {c1[j]})" for j in range(4)]
    out.append(f"  have t{k+1} := tileP_sum (gDiff K S) ({stl}) ({word}) {cs[0]} {cs[1]} {cs[2]} {cs[3]} (fun h h0 h1 => by\n"
               f"    rw [{'hLa' if x=='a' else 'hLb'}] at h1\n"
               f"    rw [hg, {app(w2,'2')}, {app(w1,'1')}]\n"
               f"    unfold Fz; ring)")
out.append(f"  have tt := tileP_zero (gDiff K S) ({starts_l[6]}) (subPN K (List.drop 6 VP)) (fun h h0 _ => by\n"
           f"    rw [hg, Hpw_right hR0 hW2 hW2' (by linarith), Hpw_right hR0 hW1 hW1' (by linarith)]; ring)")
out.append("  rw [t1, t2, t3, t4, t5, t6, tt]")
out.append("  rw [h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b, hLa, hLb]")
out.append("  clear_value X Y R l1 l2")
out.append("  subst hR hl1 hl2")
out.append("  simp only [cf0a, cf0b, cf1a, cf1b, cf2a, cf2b, cf3a, cf3b, Fz, laP, R0P, lo1P, lo2P, rhoP]")
tot=0
for k in range(6):
    x=letters[k]; L=X*(la if x=="a" else 1)
    w2,w1=pieces[k]
    c2=pcoef(w2,l2,st_s[k]); c1=pcoef(w1,l1,st_s[k])
    for j in range(4):
        tot+=(c2[j]-c1[j])*(cf(j,x,X,Y)+rho*L**(j+1)/(j+1))
target=Y*X**2*((4+2*s)*X+s)
q,r=red(tot-target); assert r==0, r
assert sp.expand(q).free_symbols <= {s,X,Y}, sp.expand(q).free_symbols
out.append(f"  linear_combination ({lean_poly(q)}) * h5")
code="\n".join(out)+"\n"
f="TorquatoStillinger/Laminate3DQ2/Window.lean"
t=open(f).read()
i=t.index("  -- generic evaluation of the two kernels on a tile")
j=t.index("\nend\n\nend TorquatoStillinger.Q2")
t=t[:i]+"  -- generic evaluation of the two kernels on a tile\n"+code+t[j:]
open(f,"w").write(t)
print("ok")
