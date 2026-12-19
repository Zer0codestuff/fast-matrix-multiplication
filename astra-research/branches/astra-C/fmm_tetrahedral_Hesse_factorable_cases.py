"""Finite exact Laurent exclusion in the pure-cube-plus-xyz local factorable class."""
from pathlib import Path
from itertools import product
from fractions import Fraction
from sympy import Poly, sympify, symbols, QQ
import argparse,json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);a=P.parse_args()
J=json.loads(Path('C-FMM-180-pure-defect-sparse-Pfaffians.json').read_text())
N=tuple(map(sympify,J['names']))
ONE=(Fraction(1),Fraction(0));ZERO=(Fraction(0),Fraction(0))
def ksum(a,b):return (a[0]+b[0],a[1]+b[1])
def kmul(a,b):return (a[0]*b[0]-3*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def kpow(x,n):
    z=ONE
    for _ in range(n):z=kmul(z,x)
    return z
def rp(x):return Fraction(str(x))
# P_j=3(1-2*sigma_j) xyz - tx*x^3-ty*y^3-tz*z^3. Hess(P_j)=18P_j.
D=[(Fraction(3),Fraction(0)),(Fraction(-3),Fraction(0)),
   (Fraction(0),Fraction(1)),(Fraction(0),Fraction(-1))]
SIG=[((3-d[0])/6,-d[1]/6) for d in D]
CUB=[(-d[0]/9,-d[1]/9) for d in D]
raw=sorted(J['equations'],key=lambda R:(R['monomials'],R['degree']))
PP=[];seen=set()
for k,R in enumerate(raw):
    P0=Poly(sympify(R['poly']),*N,domain=QQ).primitive()[1]
    if P0.LC()<0:P0=-P0
    sig=tuple((u,rp(q)) for u,q in P0.terms())
    if sig in seen:continue
    seen.add(sig);PP.append((sig,R))
print('primitive equations',len(PP),flush=True)
cases=list(product(range(4),repeat=4));out=[];sur=[]
for I in cases:
    H=[j for j in range(4) if I[j]>=2]
    Hix={j:i for i,j in enumerate(H)}
    S=[[kpow(SIG[I[j]],k) for k in range(5)] for j in range(4)]
    C=[[kpow(CUB[I[j]],k) for k in range(5)] for j in range(4)]
    for F0,R in PP:
        Z={}
        for m,c in F0:
            ex=[0]*(2*len(H));q=(c,Fraction(0));good=True
            for j in range(4):
                ux,uy,uz,g=m[4*j:4*j+4]
                if j not in Hix:
                    if ux or uy or uz:good=False;break
                else:
                    l=Hix[j];ex[2*l]+=ux-uz;ex[2*l+1]+=uy-uz
                    q=kmul(q,C[j][uz])
                q=kmul(q,S[j][g])
                if q==ZERO:good=False;break
            if good:
                ex=tuple(ex);s=ksum(Z.get(ex,ZERO),q)
                if s!=ZERO:Z[ex]=s
                elif ex in Z:del Z[ex]
        if len(Z)==1:
            m,c=next(iter(Z.items()))
            out.append(dict(types=I,Hesse_slots=H,exponents=m,coefficient=list(map(str,c)),
                          polynomial=R['poly'],x=R['x'],y=R['y'],pfaffian=R['pfaffian']))
            break
    else:sur.append(I)
print('exclusions',len(out),'survivors',len(sur),sur,flush=True)
Path(a.out).write_text(json.dumps(dict(cell_types=['normal+','normal-','Hesse+','Hesse-'],
   quadratic_generator_square=-3,excluded=out,survivors=sur),separators=(',',':')))
