#!/usr/bin/env python3
"""All quadratic exceptional-unit endpoint companion types; free middle integer trace."""
from pathlib import Path
import json,hashlib
import sympy as sp
from sympy import QQ,Poly,Symbol
from sympy.polys.rings import ring
x,y=sp.symbols('x y')
N=[(a,b)for b in (-1,1)for e in (-1,1)for a in (1+b-e,)]
def run():
 fn=Path('verify-D1069-DPS48-independent-vertex-integral-laurent.json')
 D=json.loads(fn.read_text())['slot_factors']
 Q=[]
 for ax in range(3):
  b=(ax+1)%3
  # The non-middle endpoint is represented algebraically; the other endpoint is y.
  e=ax if ax!=1 else b
  f=b if ax!=1 else ax
  for a,c in N:
   K=QQ.alg_field_from_poly(Poly(x*x-a*x+c,x),alias='a')
   u=K.unit;v,Y=ring('y',K)
   for h,S in enumerate(D):
    W=[]
    for _,M in S[ax]:
     w=v.zero
     for z,k in M:
       w+= v.ground_new(k*u**z[e])*Y**z[f]
     if w:W.append(w)
    assert W
    g=W[0].monic()
    for w in W[1:]:
     g=g.gcd(w).monic()
     if g.degree()==0:break
    while g.degree()>0 and not g.get((0,),K.zero):g=g//Y
    if g.degree()==0:continue
    V=g.as_expr();A=K.ext
    T=sp.Poly(V,y,extension=True)
    bs=[]
    for dig in sp.factor_list(sp.resultant(sp.expand(V.subs(A,x)),x*x-a*x+c,x),y)[1]:
     F,mu=dig;F=sp.Poly(F,y,domain=QQ).monic();e0=F.degree()
     if e0 not in (1,2) or any(t.q!=1 for t in F.all_coeffs())or abs(F.TC())!=1:continue
     if ax==2 and (e0!=2 or abs(F.eval(1))!=1):continue
     f0=v.from_expr(F.as_expr())
     if g.gcd(f0).degree()>0:bs.append(F.all_coeffs())
    Q.append(dict(axis=ax,slot=h,endpoint=e,endpoint_trace=a,endpoint_det=c,gcd=str(V),compatible=[list(map(int,k))for k in bs]))
    print(Q[-1],flush=True)
 O={'source_sha':hashlib.sha256(fn.read_bytes()).hexdigest(),'endpoint_types':N,
    'checks':3*48*len(N),'nontrivial_gcd':Q,'all_compatible':sum(bool(z['compatible']) for z in Q)}
 f=Path('scout-D1088-DPS48-native-empty-cells.json');s=json.dumps(O,indent=2)+'\n';f.write_text(s);print(O['all_compatible'],hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__':run()
