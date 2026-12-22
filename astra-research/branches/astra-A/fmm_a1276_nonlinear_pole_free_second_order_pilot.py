"""Quadratic compatibility and trace drift outside single-axis surgery."""
from pathlib import Path
import collections as co,itertools as it,math,json,sys
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1273_full_jacobian_root_surgery import columns,load
P=m.P
W=(1296,36,1)
def modpoly(A):
    return {i:x for i,z in A.items()if (x:=m.pm(Q(z)))}
def madd(A,B,c):
    for i,b in B.items():
        w=(A.get(i,0)+b*c)%P
        if w:A[i]=w
        else:A.pop(i,None)
def rankadd(R,B):
    R=R.copy()
    while R:
        k=min(R);a=R[k]
        if k not in B:
            u=pow(a,-1,P);B[k]={i:v*u%P for i,v in R.items()};return True
        madd(R,B[k],-a)
    return False
def tangent_norm(S,X):
    Q0=co.defaultdict(lambda:[{}, {}, {}])
    for j,c in X.items():
        i,v=divmod(j,108);h,k=divmod(v,36)
        Q0[i][h][k]=c
    A=m.canonical_diff(S,Q0)
    return {108*i+36*h+k:v for (i,h,k),v in A.items()}
def native(S):
    U=[]
    for h in range(3):
        j=(h+1)%3
        for a,b in it.product(range(6),repeat=2):
            R={}
            for i,F in enumerate(S):
                W0=[{}, {}, {}]
                W0[h]={k//6*6+b:v for k,v in F[h].items()if k%6==a}
                W0[j]={6*a+k%6:-v for k,v in F[j].items()if k//6==b}
                for g in range(3):
                    for k,v in W0[g].items():R[108*i+36*g+k]=v
            U.append(('physical',tangent_norm(S,R)))
    for h,i,j in m.extra_same_rays(S):
        a,b=(h+1)%3,(h+2)%3;F,G=S[i],S[j];r=min(F[h]);g=F[h][r]/G[h][r]
        R={108*i+36*a+k:v for k,v in G[a].items()}
        R.update({108*j+36*b+k:-g*v for k,v in F[b].items()})
        U.append(('shear',tangent_norm(S,R)))
    return U
def delta_trace_col(S):
    R=[]
    for F in S:
        for h in range(3):
            for k in range(36):
                V=F.copy();V[h]={k:Q(1)};R.append(m.trace(V))
    return R
def projector(S):
    P0={};C=columns(S);T=delta_trace_col(S)
    for i,D in enumerate(C):
        R=modpoly(D);q=m.pm(Q(T[i]));B={i//108:q}if q else {}
        while R:
            k=min(R);a=R[k]
            if k not in P0:
                u=pow(a,-1,P)
                P0[k] = ({i:v*u%P for i,v in R.items()},{i:v*u%P for i,v in B.items()});break
            X,Y=P0[k];madd(R,X,-a);madd(B,Y,-a)
        else:
            assert not B
    return P0
def qcoeff(S,X,Y=None,degree=2):
    if Y is None:Y=X;self=True
    else:self=False
    def bank(A):
        H=co.defaultdict(lambda:[{}, {}, {}])
        for j,c in A.items():
            i,k=divmod(j,108);h,v=divmod(k,36);H[i][h][v]=c
        return H
    A=bank(X);B=bank(Y);R={};tr={}
    for i in A.keys()&B.keys():
        if degree==2:
            axes=[(a,b)for a in range(3)for b in range(a+1,3)] if self else [(a,b)for a in range(3)for b in range(3)if a!=b]
        else:
            assert self;axes=[(0,1)]
        for a,b in axes:
            F=S[i].copy();F[a]=A[i][a];F[b]=B[i][b]
            if degree==3:F[2]=A[i][2]
            for (j,u),(k,v),(l,t) in it.product(*(V.items()for V in F)):
                z=1296*j+36*k+l;e=R.get(z,0)+u*v*t
                if e:R[z]=e
                else:R.pop(z,None)
                if j%6==k//6 and k%6==l//6 and l%6==j//6:tr[i]=tr.get(i,0)+u*v*t
    return R,{i:v for i,v in tr.items()if v}
def reduced(P0,C,I):
    R=modpoly(C);v=modpoly(I); out={}
    while R:
        k=min(R);a=R[k]
        if k not in P0:out[k]=R.pop(k);continue
        X,Y=P0[k];madd(R,X,-a);madd(v,Y,-a)
    return out,v
def roots(F):
    if not any(F):return None
    d=len(F)-1
    while d and not F[d]:d-=1
    if not d:return []
    if d==1:return [-F[0]*pow(F[1],-1,P)%P]
    # P = 1 mod 4; use SymPy over the small known prime for Tonelli-Shanks.
    from sympy.ntheory import sqrt_mod
    q=pow(2*F[2],-1,P)
    return [(-F[1]+v)*q%P for v in sqrt_mod((F[1]**2-4*F[0]*F[2])%P,P,all_roots=True)]
def main():
    H=json.loads(Path('FMM-A1273-full-jacobian-root-surgery-result.json').read_text())[0]
    S=load(H['source']);K=[{i:Q(v)for i,v in U}for U in H['kernel']]
    B={};cnt=co.Counter()
    for tag,X in native(S):
        if rankadd(modpoly(X),B):cnt[tag]+=1
    Z=[]
    test=sorted((tangent_norm(S,X)for X in K),key=lambda d:(len({k//108 for k in d}),len(d)))
    for X in test:
        if rankadd(modpoly(X),B):Z.append(X)
    print('normalized native',cnt,'extra',len(Z),'normalized null rank',len(B),flush=True)
    data=[];sl=co.Counter();P0=projector(S);assert len(P0)==16111
    red=[]
    for j,X in enumerate(Z):
        a,b=qcoeff(S,X);r,v=reduced(P0,a,b);red.append((r,v))
        if not r:sl[str(('single_lift',bool(v)))]+=1
        if not r and v: print('TRACE MOVE single',j,len(v),flush=True)
        if not a:
            c,d=qcoeff(S,X,degree=3)
            if not c and b:print('EXACT LINE WITH TRACE MOVE',j,flush=True)
        data.append(dict(j=j,coordinates=[[i,str(c)]for i,c in sorted(X.items())],obstruct=len(r),second_trace=len(v),support=len({i//108 for i in X})))
    # Only small-support extras are tested pairwise; all singles above.
    V=[j for j,T in enumerate(data)if T['support']<=18]
    roots0=[]
    for i,j in it.combinations(V,2):
        X,Y=Z[i],Z[j];r0,v0=red[i];r2,v2=red[j]
        r1,v1=reduced(P0,*qcoeff(S,X,Y))
        keys=r0.keys()|r1.keys()|r2.keys()
        if not keys:
            rs=[1,2,P-1]
        else:
            k=min(keys);rs=roots([r0.get(k,0),r1.get(k,0),r2.get(k,0)])
            rs=[a for a in rs if a and all((r0.get(k,0)+a*r1.get(k,0)+a*a*r2.get(k,0))%P==0 for k in keys)]
        for a in rs:
            v=v0.copy();madd(v,v1,a);madd(v,v2,a*a)
            sl[str(('pair_lift',bool(v)))]+=1
            if v:roots0.append((i,j,a,len(v)));print('TRACE MOVE pair',roots0[-1],flush=True)
    print('counts',sl,'tested pairs',len(V)*(len(V)-1)//2,flush=True)
    with Path('FMM-A1276-nonlinear-pole-second-order-pilot-result.json').open('x')as file:
        json.dump(dict(native=cnt,data=data,pair_roots=roots0,counts=sl,pair_directions=V),file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
