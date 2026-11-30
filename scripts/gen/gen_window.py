"""Generate the tail of `window_diff` in Laminate3D/Window.lean (tile-by-tile evaluation and the
final linear_combination over Q(√5))."""
import sympy as sp
src=open("scripts/gen/gen_closed.py").read().split("out=[]")[0]
ns={}; exec(src,ns)
cf=ns["cf"]; s,X,Y=ns["s"],ns["X"],ns["Y"]; red=ns["red"]; lean_poly=ns["lean_poly"]
S,h=sp.symbols("S h")
la=2+s; R0=(4*la+1)/2; lo1=la+R0; lo2=2*la+R0; rho=sp.Rational(1,2)-s/10
R=X*R0; l1=S+X*lo1; l2=S+X*lo2; w=X*la
Fz=lambda z: R**2*z-z**3/3
def pcoef(piece,l,st):
    d=l-st; e=l+w-st
    if piece=="P1": return [Fz(R)-Fz(d), R**2-d**2, d, sp.Rational(-1,3)]
    if piece=="P2": return [Fz(e)-Fz(d), e**2-d**2, -(e-d), 0]
    if piece=="P3": return [Fz(e)-Fz(-R), e**2-R**2, -e, sp.Rational(1,3)]
    return [0,0,0,0]
def lpc(piece,l,st):  # Lean strings for coefficients
    d=f"({l} - ({st}))"; e=f"({l} + X * laP - ({st}))"
    if piece=="P1": return [f"(Fz R R - Fz R {d})", f"(R ^ 2 - {d} ^ 2)", d, "(-1 / 3 : ℝ)"]
    if piece=="P2": return [f"(Fz R {e} - Fz R {d})", f"({e} ^ 2 - {d} ^ 2)", f"(-({e} - {d}))", "(0 : ℝ)"]
    if piece=="P3": return [f"(Fz R {e} - Fz R (-R))", f"({e} ^ 2 - R ^ 2)", f"(-{e})", "(1 / 3 : ℝ)"]
    return ["(0 : ℝ)"]*4
# tiles: (start lean, start sympy, letter, piece W2, piece W1, lemma args)
starts_l=["S + X * laP"]
for k in range(1,4): starts_l.append(starts_l[-1]+" + X * laP")
starts_l.append(starts_l[-1]+" + X * laP")          # st5 (letter b)
starts_l.append(starts_l[-1]+" + X * 1")            # st6
starts_l.append(starts_l[-1]+" + X * laP")          # st7
tail_l=starts_l[-1]+" + X * laP"
st_s=[S+w,S+2*w,S+3*w,S+4*w,S+5*w,S+5*w+X,S+6*w+X]
letters=["a","a","a","a","b","a","a"]
pieces=[("Z","P1"),("P1","P2"),("P2","P2"),("P2","P2"),("P2","P2"),("P2","P3"),("P3","Z")]
lem={"P1":"Hpw_P1","P2":"Hpw_P2","P3":"Hpw_P3","Zl":"Hpw_left","Zr":"Hpw_right"}
out=[]
out.append("  have hg : ∀ t, gDiff K S t = Hpw R l2 (l2 + X * laP) t - Hpw R l1 (l1 + X * laP) t := fun t => rfl")
for k in range(7):
    stl=starts_l[k]; x=letters[k]; w2,w1=pieces[k]
    word="subPN K [false]" if x=="a" else "subPN K [true]"
    L="X * laP" if x=="a" else "X * 1"
    c2=lpc(w2,"l2",stl); c1=lpc(w1,"l1",stl)
    cs=[f"({c2[j]} - {c1[j]})" for j in range(4)]
    def app(piece,win):
        if piece=="Z":
            # left or right zero
            return (f"Hpw_left hR0 hW{win} hW{win}' (by linarith)" if (win=="2" and k==0) else
                    (f"Hpw_left hR0 hW{win} hW{win}' (by linarith)" if k<=1 and win=="2" else f"Hpw_right hR0 hW{win} hW{win}' (by linarith)"))
        return f"{lem[piece]} hR0 hW{win} hW{win}' (by linarith) (by linarith)"
    out.append(f"  have t{k+1} := tileP_sum (gDiff K S) ({stl}) ({word}) {cs[0]} {cs[1]} {cs[2]} {cs[3]} (fun h h0 h1 => by\n"
               f"    rw [{'hLa' if x=='a' else 'hLb'}] at h1\n"
               f"    rw [hg, {app(w2,'2')}, {app(w1,'1')}]\n"
               f"    unfold Fz; ring)")
out.append(f"  have tt := tileP_zero (gDiff K S) ({tail_l}) (subPN K (List.drop 8 VP)) (fun h h0 _ => by\n"
           f"    rw [hg, Hpw_right hR0 hW2 hW2' (by linarith), Hpw_right hR0 hW1 hW1' (by linarith)]; ring)")
out.append("  rw [t0, t1, t2, t3, t4, t5, t6, t7, tt]")
out.append("  rw [h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b, hLa, hLb]")
out.append("  clear_value X Y R l1 l2")
out.append("  subst hR hl1 hl2")
out.append("  simp only [cf0a, cf0b, cf1a, cf1b, cf2a, cf2b, cf3a, cf3b, Fz, laP, R0P, lo1P, lo2P, rhoP]")
# sympy total
tot=0
for k in range(7):
    x=letters[k]; L=X*(la if x=="a" else 1)
    w2,w1=pieces[k]
    c2=pcoef(w2,l2,st_s[k]); c1=pcoef(w1,l1,st_s[k])
    for j in range(4):
        tot+=(c2[j]-c1[j])*(cf(j,x,X,Y)+rho*L**(j+1)/(j+1))
target=Y*X**2*((57+25*s)*X+(1+s))
q,r=red(tot-target); assert r==0, r
assert sp.expand(q).free_symbols <= {s,X,Y}, sp.expand(q).free_symbols
out.append(f"  linear_combination ({lean_poly(q)}) * h5")
code="\n".join(out)+"\n"
f="TorquatoStillinger/Laminate3D/Window.lean"
t=open(f).read()
i=t.index("  -- generic evaluation of the two kernels on a tile")
j=t.index("\nend\n\nend TorquatoStillinger")
t=t[:i]+code+t[j:]
open(f,"w").write(t)
print("ok")
