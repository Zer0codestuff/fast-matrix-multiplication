"""Exact projective term gauge and CSE portfolio on the five-parameter DPS chart."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import product,combinations
from flint import fmpq,fmpq_mpoly_ctx,fmpq_mat
from scout_DPS48_F37_curve_arithmetic import base,ref,emit
from construct_DPS48_two_parameter_surface import mat,vec
from projective_public import primitive
from slp_tools import calc,transpose,tensor_ok,fmt,info
import json,time,sys

H=json.loads(Path('DPS48-FIVE-PARAMETER-CHART-EXACT.json').read_bytes());ctx=fmpq_mpoly_ctx.get(('s','t','u','w'))
def mp(N):return ctx.from_dict({tuple(g):fmpq(x)for *g,x in N})
A,B,C=[[[mp(U)for U in R]for R in Q]for Q in H['numerators']];D=mp(H['denominator'])
L=set(json.loads(Path('DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json').read_bytes())['partial_slots']);P,Q=[mat(X)for X in json.loads(Path('DPS48-F37-PROJECTOR-SURFACE-EXACT.json').read_bytes())['projectors']]
I=fmpq_mat(16,16)
for i in range(16):I[i,i]=1
def fq(v):return fmpq(v.numerator,v.denominator)
def ff(x):return F(int(x.numerator),int(x.denominator))
def evaluate(W,ss,e,phase):
    s=[fq(x)for x in ss];T=[[h(*s)for h in R]for R in W]
    if phase==2:
        d=D(*s);return [tuple(ff(x/d)for x in R)for R in T]
    M=(P,Q)[phase];Z=I+M*(fq(e)**(-1 if phase==0 else 1)-1)
    return [tuple(vec(Z*fmpq_mat(16,1,R)))if r in L else tuple(ff(x)for x in R)for r,R in enumerate(T)]
def aa(V,X):return tuple(v*x for v,x in zip(V,X,strict=True))
def sc(z,X):return tuple(z*x for x in X)
def norm(V):
    q,s=primitive(V);return q,F(s)
def C0(v):
    u=tuple(v);w=tuple(-x for x in v)
    return min(u,w)
mask=lambda W:sum(1<<i for i,x in enumerate(W)if x)
SIG=[]
for W in base:
    U,_=calc(W);P0={C0(V)for V in U};R0=set(norm(V)[0]for V in U)
    S={C0(tuple(u+x for u,x in zip(V,W,strict=True)))for V,W in combinations(U,2)}
    S.update(C0(tuple(u-x for u,x in zip(V,W,strict=True)))for V,W in combinations(U,2))
    SIG.append((P0,R0,S,tuple(set(mask(V)for V in U))))

def cost(W,k):
    U,V,S,MM=SIG[k]
    X=C0(W)
    if X in U:return 0
    if X in S or norm(X)[0]in V:return 1
    nn=sum(bool(x)for x in W);c=sum(bool(x)and abs(x)!=1 for x in W)
    m=mask(X);t=min(((m^r).bit_count()for r in MM),default=nn)
    return min(nn-1+c,2*t+2+c)
def cand(V,W,k):
    R={F(1)}
    q,s=norm(V);w,sw=norm(W)
    if s and sw:R.update((1/s,sw/s))
    if q==w and s:R.add(sw/s)
    for x,y in zip(V,W,strict=True):
        if x and y:R.add(y/x)
        if abs(x)in (F(1,2),F(2)):R.add(F(1,1)/abs(x))
    return sorted(((cost(sc(a,V),k),a)for a in R if a),key=lambda q:(q[0],abs(q[1]-1),q[1]))[:3]
def scores(U,k):
    c=0;m=0;s=0
    for A,B in zip(U,ref[k],strict=True):
        q,x=norm(A);r,y=norm(B)
        c+=q!=r;m+=sum(bool(v)for v in A);s+=cand(A,B,k)[0][0]
    return (s,c,m)
def combo(X):
    V=[[],[],[]]
    for r,T in enumerate(zip(*X,strict=True)):
        R=[cand(V0,ref[k][r],k)for k,V0 in enumerate(T)]
        U=[]
        for (c,a),(d,b)in product(R[0],R[1]):
            e=(a*b)**-1;U.append((c+d+cost(sc(e,T[2]),2),a,b,e))
        for (c,a),(e,d)in product(R[0],R[2]):
            b=(a*d)**-1;U.append((c+e+cost(sc(b,T[1]),1),a,b,d))
        for (c,b),(e,d)in product(R[1],R[2]):
            a=(b*d)**-1;U.append((c+e+cost(sc(a,T[0]),0),a,b,d))
        e,*gg=min(U,key=lambda x:(x[0],sum(abs(a-1)for a in x[1:])))
        for k in range(3):V[k].append(sc(gg[k],T[k]))
    return V
def main():
    pts=(F(0),F(1,16),F(-1,16),F(1,4),F(-1,4),F(1,3),F(-1,3),F(1,2),F(-1,2))
    W=[];tm=time.monotonic();z=F(0)
    for v in (F(1),F(-1),F(2),F(1,2)):
        L0=[];R0=[]
        for s,t in product(pts,repeat=2):
            X=evaluate(A,(s,t,z,z),v,0);Y=evaluate(B,(z,z,s,t),v,1)
            L0.append((scores(X,0),s,t,X));R0.append((scores(Y,1),s,t,Y))
        L0.sort(key=lambda x:x[0]);R0.sort(key=lambda x:x[0])
        print('v',v,'top A',[(a,str(s),str(t))for a,s,t,X in L0[:8]],'top B',[(b,str(s),str(t))for b,s,t,Y in R0[:8]],time.monotonic()-tm,flush=True)
        for A0,B0 in product(L0[:4],R0[:4]):
            p0,s,t,X=A0;q0,u,w,Y=B0
            Z=evaluate(C,(s,t,u,w),1,2)
            X0=[X,Y,Z];AX=combo(X0)
            r=sum(cost(U,k)for k,W0 in enumerate(AX)for U in W0)
            W.append((r,p0[0]+q0[0],(s,t,u,w,v),X0,AX))
    J=[]
    for a,b,ss,X,Y in sorted(W,key=lambda x:x[:2])[:25]:
        E=[emit(S,Q)for S,Q in zip(base,Y,strict=True)];op=sum(c for _,c in E)+32
        assert tensor_ok(calc(E[0][0])[1],calc(E[1][0])[1],calc(transpose(E[2][0]))[1])==[0,0,0]
        if op<201:
            T=[S for S,c in E]
            for a0,U in zip(('L','R','Pt','P'),(*T,transpose(T[2])),strict=True):Path('DPS48-5D-ARITHMETIC-'+a0+'.slp').write_text(fmt(U))
        N=dict(coordinates=list(map(str,ss)),cost=op,footprint=a,phase_cost=[c for _,c in E]);J.append(N)
        print(N,time.monotonic()-tm,flush=True)
        Path('DPS48-FIVE-CHART-MATCHED-ARITHMETIC.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':main()
