#!/usr/bin/env python3
"""Try a two-pair pole jet transplant in characteristic 3, with linear repairs."""
from collections import defaultdict, Counter
from itertools import product,combinations
from contextlib import redirect_stdout
from io import StringIO
from fractions import Fraction
import sys,json
import fmm_C995_width6_p3_polarjets as J
p=3
S=J.S
def red(F):return {i:J.mod(v)for i,v in F.items()if J.mod(v)}
def add(F,G,s=1,z=0):
    F=F.copy()
    for (i,e),v in G.items():
        w=(i,e+z);a=(F.get(w,0)+s*v)%3
        if a:F[w]=a
        else:F.pop(w,None)
    return F
def prod(T):
    out=defaultdict(int)
    for a,b,c in product(*T):
        k=(a[0],b[0],c[0],a[1]+b[1]+c[1]);out[k]=(out[k]+T[0][a]*T[1][b]*T[2][c])%3
    return {i:x for i,x in out.items()if x}
def ttadd(A,B,s=1,trim=False):
    for k,v in B.items():
        if trim and k[-1]>0:continue
        a=(A.get(k,0)+s*v)%3
        if a:A[k]=a
        else:A.pop(k,None)
def pick(q,r,S0):
    return [r[i]if i in S0 else q[i]for i in range(3)]
def diff(q,r,H=1):
    A={}
    for ss in combinations(range(3),H):
        ttadd(A,prod(pick(q,r,ss)))
    return A
u,Y=map(lambda T:[red(F)for F in T],J.pnormpair(2,4,(12,-2),(41,0)))
v,W=map(lambda T:[red(F)for F in T],J.pnormpair(3,8,(13,1),(41,0)))
bad=[tuple(map(red,J.prim(j)[0])) for j in (1,5,7,9)]
oldIntegral=[tuple(map(red,S.X11[j-1]))for j in (6,10)]
N=diff(u,Y)
ttadd(N,diff(v,W))
for T in bad:ttadd(N,prod(T))
assert all(a==13 and e>=1 for a,b,c,e in N)
# Remove the exact remainder by high-order v tangent only.
assert v[0]=={(13,1):v[0][13,1]}
ca=v[0][13,1]
dB={};dC={}
for a,b,c,e in N:
    if c==22:
        dB[b,e+1]=(-N[a,b,c,e]*pow(ca*v[2][22,-2],-1,p))%p
for a,b,c,e in N:
    if b==41:
        coeff=(N[a,b,c,e]+ca*sum(dB[b,g]*vv for (bb,g),(cc,h) in product(dB,v[2]) if bb==b and cc==c and g+h+1==e))%3
        if coeff:dC[c,e-1]=(-coeff*pow(ca*v[1][41,0],-1,p))%p
W[1]=add(W[1],dB);W[2]=add(W[2],dC)
N=diff(u,Y)
ttadd(N,diff(v,W))
for T in bad:ttadd(N,prod(T))
print("cancelled delta^-1 remainder exactly",N)
assert not N
# All four remaining primitive h1 terms live in the two top tangent spaces.
a1,b1,c1=bad[0]; a5,b5,c5=bad[1]
c12={(12,-2):1}
Y[0]=add(add(Y[0],a1,2),v[0],2)
Y[2]=add(Y[2],c12,2)
W[1]=add(W[1],u[1],1)
W[0]=add(W[0],a5,2)
bad=[]
N=diff(u,Y)
ttadd(N,diff(v,W))
assert not N, N
print("all h1 primitive terms absorbed by the two polar pairs")
# Unknown first-order free shifts X,Y' and final shifts Z,Z' and bad[k].
fixed={i:x for i,x in diff(v,W,2).items()if i[-1]<=0}
for T in oldIntegral:ttadd(fixed,prod(T),trim=True)
dest={(10*i+l,10*l+j,10*i+j,0):1 for i in range(1,3)for l in range(1,5)
      for j in range(1,3)if 10*i+l!=11}
flatA=sorted({10*i+j for i in range(1,3)for j in range(1,5)}-{11})
flatB=[10*i+j for i in range(1,5)for j in range(1,3)]
flatC=[10*i+j for i in range(1,3)for j in range(1,3)]
SCH={(a,b,c):min(a,b,c)for a,b,c in []}
def base_column(q,r,k,i,order):
    if order==1:
        T=q[:];T[k]={(i,0):1};return prod(T)
    A={}
    for j in range(3):
        if j==k:continue
        T=q[:];T[k]={(i,0):1};T[j]=r[j]
        ttadd(A,prod(T))
    return A
basis={}; desc=[]; links={}
newcols=0
def ins(V,j):
    L=[]
    while V:
        i=min(V)
        a=V[i]
        if i not in basis:
            u=pow(a,-1,p)
            basis[i]=(j,{k:v*u%3 for k,v in V.items()})
            links[j]=(u,L)
            break
        t,jj=basis[i]
        ttadd(V,jj,-a)
        L.append((t,a))
def solve(z):
    E={}
    while z:
        i=min(z)
        v=z[i]
        if i not in basis:return None,i
        j,V=basis[i]
        ttadd(z,V,-v)
        E[j]=(E.get(j,0)+v)%3
    x={}
    for j in sorted(links,reverse=True):
        if not (a:=E.get(j,0)):continue
        u,L=links[j]
        x[j]=a*u%3
        for k,b in L:E[k]=(E.get(k,0)-a*u*b)%3
    return x,None

for name,q,r,order in [('Xu',u,Y,2),('Xv',v,W,2),('Zu',u,None,1),('Zv',v,None,1)]+[(f'Z{j}',list(T),None,1)for j,T in enumerate(bad)]:
    for k in range(3):
        for i in (flatA, flatB,flatC)[k]:
            b=base_column(q,r,k,i,order)
            if not b:continue
            for e in range(-9,1-min(i[-1]for i in b)):
                desc.append((name,k,i,e))
                ins({loc[:3]+(loc[3]+e,):z for loc,z in b.items()if loc[3]+e<=0},len(desc)-1)
print("matrix rank",len(basis),"columns",len(desc))
def elementary_term11_candidates():
    yield ()
    yield ({(21,0):1},{(11,0):1},{(21,0):1})
    yield ({(23,0):1},{(31,0):1},{(21,0):1})
    for e in range(-10,11):
        for a in (1,2):
            yield ({(21,0):1,(23,e):a},{(11,0):1,(31,-e):a},{(21,0):1})
            yield ({(21,0):1,(23,e):a},{(11,0):1,(31,-e):a},{(21,0):2})
def residual(V):
    R={}
    while V:
        i=min(V)
        a=V[i]
        if i not in basis:R[i]=V.pop(i)
        else:ttadd(V,basis[i][1],-a)
    return R
def rankone_search():
    import numpy as np
    wa={i:(-2,-2,1,0)[i%10-1]for i in flatA}
    wb=dict(zip(flatB,[2,4,2,4,-1,1,0,2]))
    wc={i:(0,-2)[i%10-1]for i in flatC}
    R0=dest.copy()
    ttadd(R0,fixed,-1)
    target=residual(R0)
    def projvec(L):
        for k,v in enumerate(L):
            if v:return v==1
        return False
    As=np.asarray([L for L in product(range(3),repeat=len(flatA))if projvec(L)],dtype=np.int16)
    Cs=[L for L in product(range(3),repeat=len(flatC))if projvec(L)]
    def mk_sol(A,C,M,RHS):
        tab={}
        for d in range(M.shape[0]):
            V={i:int(v) for i,v in enumerate(M[d,:])if v}
            v=int(RHS[d])
            while V:
                i=min(V);h=V[i]
                if i not in tab:
                    u=pow(h,-1,3)
                    tab[i]=({j:x*u%3 for j,x in V.items()},u*v%3)
                    break
                U,w=tab[i]
                v=(v-h*w)%3
                for j,u in U.items():
                    a=(V.get(j,0)-h*u)%3
                    if a:V[j]=a
                    else:V.pop(j,None)
            else:
                if v:return None
        B=[0]*M.shape[1]
        for j in sorted(tab,reverse=True):
            U,w=tab[j]
            B[j]=(w-sum(B[i]*v for i,v in U.items()if i!=j))%3
        return B
    for offset in (0,-1,1,-2,2,-3,3,-4,4):
        residuals={}
        keys=set(target)
        for ia,a in enumerate(flatA):
            for ib,b in enumerate(flatB):
                for ic,c in enumerate(flatC):
                    e=wa[a]+wb[b]+wc[c]+offset
                    v=residual({(a,b,c,e):1}) if e<=0 else {}
                    residuals[ia,ib,ic]=v
                    keys.update(v)
        kidx={k:i for i,k in enumerate(sorted(keys))}
        dim=len(keys)
        ARR=np.zeros((len(flatA),len(flatB),len(flatC),dim),dtype=np.int16)
        RHS=np.zeros(dim,dtype=np.int16)
        for k,v in target.items():RHS[kidx[k]]=v
        for (ia,ib,ic),R in residuals.items():
            for k,v in R.items():ARR[ia,ib,ic,kidx[k]]=v
        print("rank-one extra search offset",offset,"quotient dim",dim,flush=True)
        for C in Cs:
            M=(As@np.einsum("abck,c->abk",ARR,np.asarray(C,dtype=np.int16)).reshape(len(flatA),-1)%3).reshape(len(As),len(flatB),dim)
            capable=np.all(np.any(M[:,:,RHS!=0],axis=1),axis=1)
            for ii in np.flatnonzero(capable):
                A=As[ii];B=mk_sol(A,C,M[ii,:,:].T,RHS)
                if B is not None:
                    yield tuple({(i,d[i]+(offset if n==2 else 0)):int(v)for i,v in zip(L,K)if v} for n,(L,K,d) in enumerate(((flatA,A,wa),(flatB,B,wb),(flatC,C,wc))))
                    return

from random import Random
import numpy as np
rng=Random(9963)
wa={i:(-2,-2,1,0)[i%10-1]for i in flatA}
wb=dict(zip(flatB,[2,4,2,4,-1,1,0,2]))
wc={i:(0,-2)[i%10-1]for i in flatC}
QQ=dest.copy()
ttadd(QQ,diff(v,W,2),-1,trim=True)
target=residual(QQ)
ARR0={}
keys=set(target)
for ia,a0 in enumerate(flatA):
 for ib,b0 in enumerate(flatB):
  for ic,c0 in enumerate(flatC):
    e=wa[a0]+wb[b0]+wc[c0]
    q=residual({(a0,b0,c0,e):1}) if e<=0 else {}
    ARR0[ia,ib,ic]=q;keys.update(q)
print("graded quotient dimension",len(keys),"target support",len(target),flush=True)
kidx={k:i for i,k in enumerate(sorted(keys))}
ARR=np.zeros((len(flatA),len(flatB),len(flatC),len(keys)),dtype=np.int16)
RHS=np.zeros(len(keys),dtype=np.int16)
for k,z in target.items():RHS[kidx[k]]=z
for (ia,ib,ic),q in ARR0.items():
 for k,z in q.items():ARR[ia,ib,ic,kidx[k]]=z
def lin(M,RHS):
    M=M.copy();RHS=RHS.copy()
    rows,cols=M.shape
    r=0;piv=[]
    for j in range(cols):
        P=np.flatnonzero(M[r:,j])
        if not len(P):continue
        k=int(P[0])+r
        if k!=r:
            M[[k,r]]=M[[r,k]];RHS[[k,r]]=RHS[[r,k]]
        if M[r,j]==2:M[r]=M[r]*2%3;RHS[r]=RHS[r]*2%3
        c=M[r+1:,j].copy()
        M[r+1:]=(M[r+1:]-c[:,None]*M[r,None])%3
        RHS[r+1:]=(RHS[r+1:]-c*RHS[r])%3
        piv.append(j);r+=1
        if r==rows:break
    residual=np.count_nonzero(RHS[r:])
    z=np.zeros(cols,dtype=int)
    for i,j in reversed(list(enumerate(piv))):
        z[j]=(RHS[i]-M[i,j+1:]@z[j+1:])%3
    return z,residual,r
def vec(T):
    return [np.asarray([T[k].get((i,w[i]),0)%3 for i in L],dtype=np.int16)
       for k,(L,w) in enumerate(((flatA,wa),(flatB,wb),(flatC,wc)))]
base=[vec(q)for q in oldIntegral]
base.append(vec(({(21,-2):1,(23,1):1},{(11,2):1,(31,-1):1},{(21,0):1})))
base += [vec(q)for q in [tuple(map(red,J.prim(j)[0]))for j in (1,5,7,9)]]
NREG=7
def build(state,mode):
    if mode==0: M=[np.einsum("abcr,b,c->ra",ARR,B,C)%3 for A,B,C in state]
    if mode==1: M=[np.einsum("abcr,a,c->rb",ARR,A,C)%3 for A,B,C in state]
    if mode==2: M=[np.einsum("abcr,a,b->rc",ARR,A,B)%3 for A,B,C in state]
    return np.concatenate(M,axis=1)
best=999
beststate=base
for trial in range(10000):
    if trial==0:S0=[[a.copy()for a in item]for item in base]
    elif trial%10==0:S0=[[np.asarray([rng.randrange(3)for x in a],dtype=np.int16)for a in item]for item in base]
    else:
        S0=[[a.copy()for a in item]for item in beststate]
        for j in range(1+trial%4):
            k=rng.randrange(3);i=rng.randrange(NREG);v=rng.randrange(len(S0[i][k]))
            S0[i][k][v]=(S0[i][k][v]+1+rng.randrange(2))%3
    sw=rng.sample(range(3),3)
    for mode in sw*2:
        out,r,rank=lin(build(S0,mode),RHS)
        for i,b in enumerate(np.split(out,NREG)):S0[i][mode]=b.astype(np.int16)
        if r<best:
            best=r;beststate=[[a.copy()for a in item]for item in S0]
            print("best residual",r,"linear rank",rank,"trial",trial,"mode",mode,flush=True)
        if r==0:
            with open("C-FMM-999-width4-corner-F3-regular-witness.json","w") as f:
                json.dump([[a.tolist()for a in q]for q in S0],f)
            print("FOUND regular triples",trial,mode)
            sys.exit(0)
    if trial>0 and trial%3000==0:print("PROGRESS",trial,best,flush=True)
print("NONE IN SCOPE",best)
