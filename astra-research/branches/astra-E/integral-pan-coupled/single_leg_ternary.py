#!/usr/bin/env python3
"""Exact low-rank recompression of same-first-factor sparse zero-Pan groups."""
from itertools import product,combinations
from fractions import Fraction as Q
from collections import defaultdict,Counter
import gzip,sys,json,hashlib
from merge_sparse_zero import read,merges

def RREF(A,r):
    M={};p=[]
    for i,row in enumerate(A):
        q=list(map(Q,row))
        for j,z in sorted(M.items()):
            v=q[j]
            if v:q=[x-v*y for x,y in zip(q,z)]
        if any(q):
            j=next(k for k,x in enumerate(q)if x)
            M[j]=[x/q[j]for x in q];p.append(i)
        if len(p)==r:return p
    return p
def inv(M):
    r=len(M);A=[[Q(v)for v in x]+[Q(i==k)for i in range(r)]for k,x in enumerate(M)]
    for j in range(r):
        i=next((k for k in range(j,r)if A[k][j]),None)
        if i is None:return
        A[i],A[j]=A[j],A[i]
        z=A[j][j];A[j]=[q/z for q in A[j]]
        for k in range(r):
            if k!=j and A[k][j]:
                z=A[k][j];A[k]=[p-z*q for p,q in zip(A[k],A[j])]
    return [x[r:]for x in A]
def mul(A,B):return [[sum(x*y for x,y in zip(a,b))for b in zip(*B)]for a in A]
def fast(terms,a):
    b,c=(a+1)%3,(a+2)%3
    L=len(terms)
    if L>5:return
    # Screen rank with integer gram matrices before allocating a physical submatrix.
    S=[s for s,_ in terms];X=[dict(T[b])for _,T in terms];Y=[dict(T[c])for _,T in terms]
    A=[[sum(v*y.get(i,0)for i,v in x.items())for y in X]for x in X]
    B=[[sum(v*y.get(i,0)for i,v in x.items())for y in Y]for x in Y]
    I=RREF(mul([[a*s for a,s in zip(r,S)]for r in A],B),L);r=len(I)
    if r==L:return
    if not r:return []
    A0=sorted(set().union(*X));B0=sorted(set().union(*Y))
    M=[[sum(s*x.get(i,0)*y.get(j,0)for s,x,y in zip(S,X,Y))for j in B0]for i in A0]
    if max(abs(x)for t in M for x in t)>=L:return
    R=RREF(list(zip(*M)),r)
    assert len(R)==r
    Q0=[[row[j]for j in R]for row in M]
    F=RREF(Q0,r)
    N=[Q0[k]for k in F]
    W=inv(N)
    assert W
    P=[M[k]for k in F]
    C=[]
    for q in product((-1,0,1),repeat=r):
        if not any(q) or next(v for v in q if v)!=1:continue
        L0=[k[0]for k in mul(Q0,mul(W,[[x]for x in q]))]
        if all(x in(-1,0,1)for x in L0):
            C.append((q,tuple((i,int(x))for i,x in zip(A0,L0)if x)))
    for W0 in combinations(C,r):
        L1=inv(list(zip(*(q for q,z in W0))))
        if not L1:continue
        M0=mul(L1,P)
        if not all(x in(-1,0,1)for z in M0 for x in z):continue
        new=[]
        for (_,l),z in zip(W0,M0):
            t=tuple((j,int(x))for j,x in zip(B0,z)if x)
            assert l and t
            s=t[0][1]
            Q1=[None]*3;Q1[a]=terms[0][1][a];Q1[b]=l;Q1[c]=tuple((j,s*x)for j,x in t)
            new.append((s,tuple(Q1)))
        # Every matrix entry of the proposed regrouping is independently reconstructed.
        X0=[dict(T[b])for _,T in new];Y0=[dict(T[c])for _,T in new];S0=[s for s,_ in new]
        assert M==[[sum(s*x.get(i,0)*y.get(j,0)for s,x,y in zip(S0,X0,Y0))for j in B0]for i in A0]
        return new

def recouple(T,a):
    G=defaultdict(list)
    for s,W in T:G[W[a]].append((s,W))
    K=[];J=Counter()
    for key,L in G.items():
        P=fast(L,a) if len(L)>1 else None
        if P is not None:J[len(L),len(P)]+=1;K+=P
        else:K+=L
    return K,J
def main():
 p=sys.argv[1]
 with gzip.open(p,'rt')as f:n,T=read(f)
 initial=len(T);L=[]
 for r in range(10):
    t=len(T)
    for a in range(3):
        T,J=recouple(T,a);L.append(dict(pass_id=r,leg=a,groups={str(i):j for i,j in J.items()}))
        for b in range(3):T,_,_=merges(T,b)
    if len(T)==t:break
 z=dict(n=n,before=initial,after=len(T),savings=initial-len(T),log=L)
 if len(sys.argv)>2:
  path=sys.argv[2]
  with open(path,'wb')as g,gzip.GzipFile(fileobj=g,filename='',mode='wb',mtime=0,compresslevel=1)as f:
   f.write(f'FMMQ1 {n} {n} {n} {len(T)}\n'.encode())
   for s,U in T:
    H=[s,1]
    for Z in U:H.extend([len(Z),*[q for v in Z for q in v]])
    f.write((' '.join(map(str,H))+'\n').encode())
  z['artifact_sha']=hashlib.file_digest(open(path,'rb'),'sha256').hexdigest()
 print(json.dumps(z),flush=True)
if __name__=='__main__':main()
