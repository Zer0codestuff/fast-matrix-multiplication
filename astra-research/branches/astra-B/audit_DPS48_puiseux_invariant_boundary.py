"""Leading scalar GL4^3-invariant obstructions to termwise DPS surface limits."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import product,combinations
from flint import fmpq,fmpq_poly
from scout_DPS48_mixed_intertwiner import load
from scout_DPS48_surface_puiseux_limits import build,tp,fs
import json,time,sys

def coeff(T,i,j,k):
    V=Counter();Y=Counter()
    for a,b,c in product(range(4),repeat=3):
        for (f,d,t),(g,e,u),(h,o,w) in product(T[i][0][4*a+b],T[j][1][4*b+c],T[k][2][4*a+c]):
            if f and g and h:
                v=t+u+w
                f0=f*g*h
                V[v]=V.get(v,fmpq_poly())+f0
                Y[v]=d*e*o
    return {i:(v,Y[i])for i,v in V.items() if v}
def mult(V,W):
    U=Counter();Y={}
    for i,(a,b) in V.items():
        for j,(c,d) in W.items():
            U[i+j]=U.get(i+j,fmpq_poly())+a*c;Y[i+j]=b*d
    return {i:(v,Y[i])for i,v in U.items()if v}
def invariants(B,cap):
    Z=[]
    for r in range(48):
        Z.append(((r,),coeff(B,r,r,r)))
    if cap==0:return Z
    for i,j in combinations(range(48),2):
        for k in range(min(cap,3)):
            a=[i]*3;b=[j]*3;a[k]=j;b[k]=i
            M=mult(coeff(B,*a),coeff(B,*b))
            if M:Z.append(((i,j,k),M))
    return Z
def vals(S,x):
    return [(I,[(t,v,c)for t,(a,b) in U.items()if (r:=tp(a,b,x))is not None for v,c in (r,)])for I,U in S if U]
def finite(V):
    i0=max((F(-v,i)for _,U in V for i,v,c in U if i>0),default=None)
    i1=min((F(-v,i)for _,U in V for i,v,c in U if i<0),default=None)
    obs=[I for I,U in V if any(i==0 and v<0 for i,v,c in U)]
    if obs or i0 is not None and i1 is not None and i0>i1:
        inter=None
    else:inter=[str(i0)if i0 is not None else '-inf',str(i1)if i1 is not None else '+inf']
    return inter,obs[:5]
def ties(V):
    # If a negative minimal value occurs, every allowed leading coefficient
    # solves all of the negative-face Laurent equations, not just one.
    K={F(w-v,i-j)for I,U in V for (i,v,c),(j,w,d)in combinations(U,2)if i!=j};L=[]
    for k in sorted(K):
        Q=None;why=[]
        for I,U in V:
            v0=min(v+k*i for i,v,c in U)
            if v0>=0:continue
            R={i:c for i,v,c in U if v+k*i==v0}
            a,b=min(R),max(R)
            P=fmpq_poly([fs(R.get(j,F(0)))for j in range(a,b+1)])
            if not P or P.degree()==0:
                Q=fmpq_poly([1]);why.append((I,str(v0),[str(e)for e in P.coeffs()]));break
            n=Q
            Q=P if Q is None else Q.gcd(P)
            if n!=Q:why.append((I,str(v0),[str(e)for e in P.coeffs()]))
            if Q.degree()==0:break
        L.append(dict(slope=str(k),restriction=None if Q is None else [str(q)for q in Q.coeffs()],cert=why))
    return L

def main(cap):
    curves=list(load());V=[];start=time.monotonic()
    for name,W in (curves[3],curves[4]):
        B=build(name,W);S=invariants(B,cap);tp0=time.monotonic();print(name,'invariants',len(S),tp0-start,flush=True)
        pp=(None,F(1,2),F(0),F(2,7))if name[0]=='F37'else (None,F(-1,8),F(1,8),F(0),F(2,7))
        for t in pp:
            x=None if t is None else fs(t);U=vals(S,x);I,O=finite(U);L=ties(U)
            R=[q for q in L if q['restriction']is None or len(q['restriction'])>1]
            E=dict(curve=name,s=str(t),untied=I,negative_t_zero_example=O,ties=L,not_excluded_ties=R)
            V.append(E);Path(f'DPS48-SURFACE-PUISEUX-INVARIANTS-cap{cap}.json').write_text(json.dumps(V,indent=2)+'\n')
            print(name,t,'untied',I,'allowed ties',[(q['slope'],q['restriction'])for q in R],'seconds',time.monotonic()-tp0,flush=True)
if __name__=='__main__':main(int(sys.argv[1])if len(sys.argv)>1 else 3)
