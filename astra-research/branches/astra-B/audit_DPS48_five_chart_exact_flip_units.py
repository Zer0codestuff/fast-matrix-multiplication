"""Find constant-after-saturation witnesses against literal factor collisions."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as F
from collections import Counter
import json,time,sys
from flint import fmpq
from scout_DPS48_five_chart_arithmetic import A,B,C,ctx,L,P,Q

ZERO=ctx.constant(0)
def divg(H,domain):
    E=H
    for f in domain:
        while E:
            a,r=divmod(E,f)
            if r:break
            E=a
    return E
def wdump(f):
    return [[*map(int,g),str(v)]for g,v in f.to_dict().items()]
def partner(U,V,d):
    for i,j in product(range(16),range(16)):
        if j<=i:continue
        X=U[i]*V[j]-U[j]*V[i]
        if not X:continue
        Z=divg(X,d)
        if Z.total_degree()==0:return dict(pos=(i,j),min=wdump(X))
    return None
def projected(U,P):
    T=[[sum((P[i,j]*u[j]for j in range(16)if P[i,j]and u[j]),ZERO)for i in range(16)]for u in U]
    S=[[x-y for x,y in zip(u,v,strict=True)]for u,v in zip(U,T,strict=True)]
    return S,T
def main():
    H=ctx.gens();pols=[8*h+z for h,z in product(H,(-1,1))]
    tm=time.monotonic();Z=[]
    for a,U0 in enumerate((A,B,C)):
        U=[];units=[]
        for r,w in enumerate(U0):
            if a==2:
                g=None
                for v in w:
                    if v:g=v if g is None else g.gcd(v)
                V=[v//g if v else v for v in w]
            else:V=w
            U.append(V)
            u=next((dict(slot=r,coord=i,poly=wdump(c))for i,c in enumerate(V)if c and divg(c,pols).total_degree()==0),None)
            if u is not None:units.append(u)
        W=[];K=[]
        if a<2:
            V0,V1=projected(U,(P,Q)[a])
        for i,j in combinations(range(48),2):
            if a==2 or (i in L)==(j in L):
                f=partner(U[i],U[j],pols)
                if f is not None:f['sector']='literal'
            else:
                f=partner(V0[i],V0[j],pols)
                if f is not None:f['sector']='I-P'
                else:
                    f=partner(V1[i],V1[j],pols)
                    if f is not None:f['sector']='P'
            if f is None:K.append((i,j))
            else:W.append(dict(pair=(i,j),**f))
        E=dict(phase=a,factor_nonzero_units=units,cert=W,unresolved=K);Z.append(E)
        print(a,'nonzero units',len(units),'resolved pairs',len(W),'unresolved',len(K),time.monotonic()-tm,flush=True)
        Path('DPS48-FIVE-CHART-EXACT-FLIP-UNITS.json').write_text(json.dumps(Z,separators=(',',':'))+'\n')
if __name__=='__main__':main()
