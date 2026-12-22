#!/usr/bin/env python3
"""Exact Borel-envelope certificate for rank-two width3 trace mask. NumPy only accelerates modular ranks."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import argparse,json
import numpy as np

class Field:
 def __init__(self,p): self.p=p
 def f(self,v):
    if not self.p:return Fraction(v)
    q=Fraction(v);return q.numerator*pow(q.denominator,-1,self.p)%self.p
 def r(self,v):return v%self.p if self.p else v
 def inv(self,v):return pow(int(v),-1,self.p) if self.p else 1/v
 def red(self,M):
    if not M:return [],[]
    A=[list(map(self.f,v)) for v in M];ps=[]
    for j in range(len(A[0])):
        k=len(ps);i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:continue
        A[i],A[k]=A[k],A[i];u=self.inv(A[k][j]);A[k]=[self.r(v*u) for v in A[k]]
        for i in range(len(A)):
            if i==k or not A[i][j]:continue
            u=A[i][j];A[i]=[self.r(a-u*b) for a,b in zip(A[i],A[k])]
        ps.append(j)
        if len(ps)==len(A):break
    return A[:len(ps)],ps
 def null(self,M,n):
    R,ps=self.red(M);B=[]
    for j in sorted(set(range(n))-set(ps)):
        x=[0]*n;x[j]=1
        for i,k in enumerate(ps):x[k]=self.r(-R[i][j])
        B.append(x)
    return B

class Model:
 def __init__(self,F,negative=False):
    self.F=F;self.negative=negative
    A=list(product(range(2),repeat=2));delete=(1,0) if negative else (1,1)
    B=[(k,j) for k,j in product(range(2),range(3)) if (k,j)!=delete];C=list(product(range(2),range(3)))
    self.A=A;self.B=B;self.C=C;self.dims=[4,5,6];self.triples=list(product(range(4),range(5),range(6)))
    e=[[int(i==j) for i in range(5)] for j in range(5)]
    sub=lambda x,y:tuple(a-b for a,b in zip(x,y))
    self.W=[[sub(e[k+2],e[i]) for i,k in A],[sub(e[4 if j==2 else j+2],e[k+2]) for k,j in B],[sub(e[i],e[4 if j==2 else j+2]) for i,j in C]]
    self.T=[(A.index((i,k)),B.index((k,j) if (k,j)!=delete else (0,0)),C.index((i,j)),1 if (k,j)!=delete else -1) for i,k,j in product(range(2),range(2),range(3)) if not negative or (k,j)!=delete]
    for g in range(2):
        z=defaultdict(int)
        for *q,c in self.T:
            assert all(not sum(self.W[m][q[m]][i] for m in range(3)) for i in range(5))
            for m in range(3):
                for j,u in self.act(m,g,q[m]).items():p=q.copy();p[m]=j;z[tuple(p)]+=c*u
        assert not any(F.r(v) for v in z.values())
    X=np.zeros(self.dims,dtype=object)
    for i,j,k,w in self.T:X[i,j,k]+=w
    self.native=[X]
 def act(self,m,g,i):
    A,B,C=self.A,self.B,self.C
    if m==0:
        x,k=A[i]
        if g==0:return {A.index((1,k)):-1} if x==0 else {}
        return {A.index((x,0)):1} if k==1 else {}
    if m==2:
        x,k=C[i]
        if g==0:return {C.index((0,k)):1} if x==1 else {}
        return {C.index((x,1)):-1} if k==0 else {}
    if g==0:return {}
    k,j=B[i];R=defaultdict(int)
    def add(z,v):
        if z in B:R[B.index(z)]+=v
        elif not self.negative:R[B.index((0,0))]-=v
    if k==0:add((1,j),-1)
    if j==1:add((k,0),1)
    return {i:x for i,x in R.items() if x}
 def frames(self,m,n):
    s=3-m-n;F=self.F;d=self.dims;P=list(product(range(d[m]),range(d[n])));J={z:i for i,z in enumerate(P)}
    b=[[sum(q[-1] for q in self.T if q[m]==i and q[n]==j and q[s]==v) for i,j in P] for v in range(d[s])]
    R,ps=F.red(b);assert len(R)==d[s];fs=sorted(set(range(len(P)))-set(ps));
    def pr(x):return [F.r(x[j]-sum(x[k]*R[i][j] for i,k in enumerate(ps))) for j in fs]
    def lift(v):
        x=[0]*len(P)
        for j,k in enumerate(fs):x[k]=v[j]
        return x
    V=[];ww={}
    for h,v in enumerate(fs):
        a,b=P[v];w=tuple(x+y for x,y in zip(self.W[m][a],self.W[n][b]));V.append(w);ww.setdefault(w,[]).append(h)
    E=[]
    for g in range(2):
        z=[]
        for r in fs:
            a,b=P[r];v=[0]*len(P)
            for k,c in self.act(m,g,a).items():v[J[k,b]]+=c
            for k,c in self.act(n,g,b).items():v[J[a,k]]+=c
            z.append(pr(v))
        E.append(z)
    return R,fs,V,ww,E,lift
 def envelopes(self,m,n):
    F=self.F;R,fs,V,weights,E,lift=self.frames(m,n);ordered=sorted(weights,key=lambda w:-(w[0]-w[1]+w[2]-w[3]));q=len(fs);B=8-len(R)
    base=[];seen=set()
    for C in combinations(range(q),B):
        c=Counter(V[j] for j in C);k=tuple(c[w] for w in ordered)
        if k in seen:continue
        seen.add(k);S={};Z=[];ex=True
        for j,w in enumerate(ordered):
            if not k[j]:continue
            inds=weights[w];constraints=[]
            for g in range(2):
                ww=list(w);ww[2*g]+=1;ww[2*g+1]-=1;ww=tuple(ww)
                if ww not in weights:continue
                ii=weights[ww]
                for x in F.null(S.get(ww,[]),len(ii)):
                    constraints.append([F.r(sum(a*E[g][i][idx] for a,idx in zip(x,ii))) for i in inds])
            D=F.null(constraints,len(inds));
            if len(D)<k[j]:break
            if len(D)>k[j]:ex=False
            S[w]=D
            for y in D:
                z=[0]*q
                for u,v in zip(y,inds):z[v]=u
                Z.append(lift(z))
        else:base.append(dict(alloc=dict(zip(ordered,k)),basis=R+Z,exact=ex))
    return base,len(seen)
 def cons(self,L,m,n):
    d=self.dims;s=3-m-n;G=self.F.null(L,d[m]*d[n]);
    return [[f[p[m]*d[n]+p[n]]*int(p[s]==v) for p in self.triples] for f,v in product(G,range(d[s]))]
 def startAB(self,A):
    return [[f[i*self.dims[1]+j]*int(k==v) for i,j,k in self.triples] for f,v in product(A,range(self.dims[2]))]
 def footprint(self,M,i,j):
    k=3-i-j;D={};F=self.F
    for a,b in product(range(self.dims[i]),range(self.dims[j])):
        w=tuple(x+y for x,y in zip(self.W[i][a],self.W[j][b]));D.setdefault(w,[]).append((a,b))
    out={};
    for w,S in D.items():
        z=[]
        for X in M:
            for c in range(self.dims[k]):
                v=[]
                for a,b in S:
                    x=[0]*3;x[i]=a;x[j]=b;x[k]=c;v.append(X[tuple(x)])
                z.append(v)
        out[w]=len(F.red(z)[1])
    return out
 def weight(self,q):return tuple(sum(self.W[i][q[i]][j] for i in range(3)) for j in range(5))

def mod(a,p):
 a=Fraction(a);return (a.numerator*pow(a.denominator,-1,p))%p

def rank_mod(M,p):
 A=M%p;r=0
 for j in range(A.shape[1]):
    z=np.flatnonzero(A[r:,j]);
    if not len(z):continue
    i=r+int(z[0]);
    if i!=r:A[[i,r]]=A[[r,i]]
    k=pow(int(A[r,j]),-1,p);A[r+1:,j:]=(A[r+1:,j:]-((k*A[r+1:,j])%p)[:,None]*A[r,j:])%p
    r+=1
    if r==A.shape[0]:break
 return r

PAIRS=[(0,1),(0,2),(1,2)]
def census(p,neg=False):
 F=Field(p);M=Model(F,neg);q=p or 1009
 S=[M.envelopes(*s) for s in PAIRS];LL=[v[0] for v in S];
 nums=[dict(alloc=x,relaxed=len(y),exact=sum(z['exact'] for z in y)) for y,x in S];
 print('p',p,'negative control',neg,'envelopes',nums,flush=True)
 C=[[M.cons(w['basis'],*s) for w in z] for s,z in zip(PAIRS[1:],LL[1:])];
 CM=[[np.array([[mod(x,q) for x in R] for R in A],dtype=np.int64) for A in Z] for Z in C]
 residual=[];evidence=[];native=[M.footprint(M.native,*s) for s in PAIRS]
 for i,A in enumerate(LL[0]):
    B=M.startAB(A['basis']);BM=np.array([[mod(x,q) for x in R] for R in B],dtype=np.int64);MX=[[Z@BM.T%q for Z in L] for L in CM]
    for j,k in product(range(len(MX[0])),range(len(MX[1]))):
        dd=len(B)-rank_mod(np.concatenate([MX[0][j],MX[1][k]],axis=0),q)
        if dd<8:continue
        E=[A,LL[1][j],LL[2][k]];Z=C[0][j]+C[1][k]
        if p:DC=np.concatenate([MX[0][j],MX[1][k]],axis=0).tolist()
        else:DC=[[sum(a*b for a,b in zip(x,v)) for v in B] for x in Z]
        D=F.null(DC,len(B));N=[np.array([F.r(sum(c*v[x] for c,v in zip(z,B))) for x in range(len(M.triples))],dtype=object).reshape(M.dims) for z in D]
        if len(N)<8:continue
        def violation(Q0):
            for ip,s in enumerate(PAIRS):
                G=M.footprint(Q0,*s)
                for w,v in G.items():
                    lim=native[ip][w]+E[ip]['alloc'].get(w,0)
                    if v>lim:return dict(pair=s,weight=w,footprint=v,allowed=lim)
            return None
        if len(N)==8:
            bad=violation(N)
            if bad is not None:evidence.append(dict(i=i,j=j,k=k,dim=8,bad=bad));continue
        if len(N)==9:
            WW={}
            for V in N:
                w={M.weight(x) for x in M.triples if V[x]};assert len(w)==1;WW.setdefault(w.pop(),[]).append(V)
            tail=[]
            for tau in WW:
                bad=violation([V for w,L in WW.items() if w!=tau for V in L]);
                if bad is not None: tail.append(dict(tau=tau,bad=bad))
            if len(tail)==len(WW):evidence.append(dict(i=i,j=j,k=k,dim=9,all_weight_hyperplanes=tail));continue
        residual.append(dict(i=i,j=j,k=k,dim=len(N)))
    print('AB',i,'residual so far',len(residual),'exact refinements',len(evidence),flush=True)
 return dict(characteristic=p,negative_control=neg,envelopes=nums,residual=residual,exact_refinements=evidence)

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--p',type=int,default=0);p.add_argument('--negative',action='store_true');a=p.parse_args()
 z=census(a.p,a.negative);print('DONE',a.p,len(z['residual']),len(z['exact_refinements']),flush=True)
 Path(f'C-FMM-1200-TRACE-MASK-BORDER8-CHAR{a.p}'+('-CONTROL' if a.negative else '')+'.json').write_text(json.dumps(z,indent=2)+'\n')
 if not a.p and not a.negative:assert not z['residual']
