"""Exact tropical feasibility at boundary of two DPS201 surfaces (literal diagonal physical weights)."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import product
from flint import fmpq,fmpq_poly
from z3 import Real,Solver,And,Or,sat,unsat,simplify
from scout_DPS48_mixed_intertwiner import load
from replay_DPS48_fixed_leg_linear_lead import fq
from audit_DPS48_curve_pair_poles import order
from construct_DPS48_second_mixed_surface import lcm
import json,time,sys
def ff(v):return F(int(v.numerator),int(v.denominator))
def fs(v):return fmpq(v.numerator,v.denominator)
def tp(a,b,z):
    if not a:return None
    if z is None:return b.degree()-a.degree(),ff(a.leading_coefficient()/b.leading_coefficient())
    x,y=order(a,z),order(b,z);h=fmpq_poly([-z,1]);a=a//h**x;b=b//h**y
    return x-y,ff(a(z)/b(z))
def build(name,W):
    L=set(json.loads(Path('DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json').read_bytes())['partial_slots'])
    J=json.loads(Path('DPS48-F37-PROJECTOR-SURFACE-EXACT.json').read_bytes())
    P,Q=[[[fmpq(x)for x in R]for R in M]for M in J['projectors']]
    S=[];U=[]
    for r,V in enumerate(W):
        R=[]
        for a,W0 in enumerate(V):
            D=fmpq_poly([1]);X=[(fq(f),fq(g))for f,g in W0]
            for f,g in X:
                if f:D=lcm(D,g)
            T=[f*(D//g)if f else f for f,g in X]
            if a==2 or r not in L:R.append([[(f,D,0)]if f else []for f in T]);continue
            P0=(P,Q)[a]
            Z=[sum((u*f for u,f in zip(R0,T,strict=True)if u and f),fmpq_poly())for R0 in P0]
            R.append([[(f-u,D,0),(u,D,-1 if a==0 else 1)]for f,u in zip(T,Z,strict=True)])
        S.append(R)
    return S
def valuations(B,x):
    return [[[[(q[0],q[1],t)for a,b,t in Y if (q:=tp(a,b,x))is not None]for Y in R]for R in T]for T in B]
def special(V):
    S=Counter()
    for X in V:
        for Y in X:
            for R in Y:
                if len(R)!=2:continue
                a,u,i=R[0];b,v,j=R[1];assert i==0 and abs(j)==1
                k=(a-b)*j;c=(-u/v)**j
                S[(k,c)]+=1
    return S
def tie(B,V,x,k,c):
    Q=[]
    for (D,Y) in zip(B,V,strict=True):
        R=[]
        for U0,V0 in zip(D,Y,strict=True):
            S=[]
            for U,V1 in zip(U0,V0,strict=True):
                if len(V1)<=1:
                    S.append([(a+k*t,q*c**t,0)for a,q,t in V1]);continue
                (a,u,t),(b,v,w)=V1
                if a+k*t!=b+k*w or u*c**t+v*c**w:
                    s=min(a+k*t,b+k*w)
                    S.append([(s,sum(q*c**d for j,q,d in V1 if j+k*d==s),0)]);continue
                # Both factors have one common polynomial denominator.
                f,g,t=U[0];h,g0,w=U[1];assert g==g0 and t==0
                e=k*w
                base=fmpq_poly([0,1])if x is None else fmpq_poly([-x,1])
                z=e if x is not None else -e
                num=f+h*base**z*fs(c**w)if z>=0 else f*base**(-z)+h*fs(c**w)
                den=g if z>=0 else g*base**(-z)
                r=tp(num,den,x)
                S.append([(*r,0)]if r is not None else [])
            R.append(S)
        Q.append(R)
    return Q
def ws(V,special=None,nogauge=False):
    z=Solver();m=[Real(f'g{a}_{i}')for a,i in product(range(3),range(4))];T=[Real(f'x{r}_{a}')for r,a in product(range(48),range(2))]
    k=Real('k');d=Real('delta')
    z.add(*(m[i]==0 for i in (0,4,8)))
    if nogauge:z.add(*(v==0 for v in m))
    if special is not None:z.add(k==special)
    guards=[]
    for r,W in enumerate(V):
        A,B=T[2*r:2*r+2];Xs=(A,B,-A-B);G=[]
        for a,vec in enumerate(W):
            Y=[]
            for i,L0 in enumerate(vec):
                j,j0=divmod(i,4)
                p=(m[j]-m[4+j0],m[4+j]-m[8+j0],m[8+j0]-m[j])[a]
                for v,c,s in L0:Y.append(p+Xs[a]+v+s*k)
            z.add(*(w>=0 for w in Y));G.append(Y)
        guards.append(And(*(v>=d for v in G[0])))
    q=z.check()
    if q!=sat:return dict(feasible=str(q))
    z.add(d>0,Or(*guards));p=z.check()
    report=dict(feasible='sat',any_drop=str(p))
    if p==sat:
        m0=z.model();report.update(slope=str(m0.eval(k,model_completion=True)),drop_margin=str(m0[d]),gauge=[str(m0.eval(u,model_completion=True))for u in m],drop=[i for i,G in enumerate(guards)if str(m0.eval(G,model_completion=True))=='True'])
    return report

def main():
    H=list(load());start=time.monotonic();R=[]
    for name,W in (H[3],H[4]):
        B=build(name,W)
        pp=(None,F(1,2),F(0),F(2,7))if name[0]=='F37'else (None,F(-1,8),F(1,8),F(0),F(2,7))
        for s in pp:
            z=fs(s)if s is not None else None
            V=valuations(B,z);Z=special(V);U=[]
            U.append(dict(type='generic',**ws(V)))
            for (k,c),n in sorted(Z.items()):
                Q=tie(B,V,z,k,c);D=ws(Q,k);U.append(dict(type='tie',k=k,c=str(c),affected=n,**D))
            item=dict(curve=name,s=str(s),cases=U);R.append(item)
            Path('DPS48-SURFACE-PUISEUX-DIAGONAL-LIMITS.json').write_text(json.dumps(R,indent=2)+'\n')
            print(name,s,len(U),Counter((t['feasible'],t.get('any_drop','none'))for t in U),time.monotonic()-start,flush=True)
if __name__=='__main__':main()
