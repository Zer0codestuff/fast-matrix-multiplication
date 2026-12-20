"""Symmetric rank-nine/ten trial for the weighted six-cycle packet."""
from pathlib import Path
import json
from itertools import product
from sympy import symbols,Poly,expand,Matrix,factor,groebner,simplify,solve
S=symbols('s:3');T=symbols('t:3');A,B,C,D,p,z=symbols('A B C D p z')
X=tuple(s+t for s,t in zip(S,T,strict=True))+tuple(s-t for s,t in zip(S,T,strict=True))
V0=(A+C,B+D,B-D,A-C,B-D,B+D)
def orb(V):
    return sum(sum(V[k]*X[(k+j)%6]for k in range(6))**3 for j in range(6))
F=sum((X[i]+X[(i+1)%6])**3+p*X[i]**3 for i in range(6))
W=orb(V0)
def scope():
    out=[];Tv=T[0]-T[1]+T[2];Sv=sum(S)
    for name,V in (('vertex',V0),('edge',(A+C,A+C,B+D,A-C,A-C,B-D))):
      for use2 in (0,1):
        FF=Poly(F-use2*z*Sv*Tv**2,*S,*T);GG=Poly(orb(V),*S,*T)
        keys=sorted({k for P in (FF,GG)for k,v in P.terms()if sum(k[3:])>0})
        L=[(k,factor(GG.coeff_monomial(k)),factor(FF.coeff_monomial(k)))for k in keys]
        R=sorted(set((a,b)for k,a,b in L),key=str);print('eq',name,use2,R,flush=True)
        for anchor in (C,D):
            G=[a.subs(anchor,1)-b for a,b in R];free=next(x for x in (C,D)if x!=anchor)
            I=groebner(G,A,B,free,z,p);print('basis',name,use2,anchor,[(str(factor(x)))for x in I.polys for x in (x.as_expr(),)],flush=True)
            out.append(dict(kind=name,use_orbit2=bool(use2),anchor=str(anchor),raw=[(list(k),str(a),str(b))for k,a,b in L],basis=[str(factor(x.as_expr()))for x in I.polys],scope='reflection-invariant six-cycle row, optional parity orbit2 freedom; purely periodic orbit3 addressed separately'))
    return out
if __name__=='__main__':
    J=scope();Path('B-E35-CROSS3-DIHEDRAL-WARING-SCOUT.json').write_text(json.dumps(J,indent=2)+'\n')
