"""Simultaneous rational basis packing of one vector flag and one covector flag."""
from pathlib import Path
from itertools import product
from random import Random
import json,sys,time
from sympy import Matrix,zeros,eye

def matrix(n,columns):
 return Matrix.hstack(*(Matrix(v)for v in columns))if columns else zeros(n,0)

def cols(M):return [tuple(M[:,j])for j in range(M.cols)]

def intersection(P,Q):
 if not P.cols or not Q.cols:return zeros(P.rows,0)
 U=Matrix.hstack(P,-Q).nullspace();V=[tuple(P*w[:P.cols,:])for w in U]
 return matrix(P.rows,[v for v in V if any(v)])

def extend(n,seq,sets):
 assert len(seq)==len(sets)
 P=[zeros(n,0)];X=[frozenset()]
 for V,S in zip(seq,sets,strict=True):
    V=matrix(n,V)if not isinstance(V,Matrix)else V;S=frozenset(S)
    assert len(S)==V.cols and V.rows==n and set(S)<=set(range(n)) and V.rank()==V.cols
    assert X[-1]<=S and Matrix.hstack(P[-1],V).rank()==V.cols
    if S==X[-1]:continue
    P.append(V);X.append(S)
 if len(X[-1])<n:P.append(eye(n));X.append(frozenset(range(n)))
 return P,X

class Sp:
 def __init__(self):self.R={}
 def add(self,V):
    W={i:c for i,c in enumerate(V)if c}
    for i,Q in sorted(self.R.items()):
        x=W.get(i,0)
        if not x:continue
        for k,c in Q.items():
            v=W.get(k,0)-x*c
            if v:W[k]=v
            else:W.pop(k,None)
    if not W:return False
    i=min(W);v=W[i];self.R[i]={j:c/v for j,c in W.items()};return True

def pack(n,vectors,vslots,covectors,cslots,prefer_units=True):
    A,L=extend(n,vectors,vslots);W,R=extend(n,covectors,cslots);m=len(A);q=len(W)
    ranks=[];bad=[]
    for i,j in product(range(m),range(q)):
        t=(W[j].T*A[i]).rank();x=len(L[i]&R[j]);ranks.append((i,j,t,x))
        if t!=x:bad.append((i,j,t,x))
    if bad:return None,dict(rank_checks=ranks,mismatches=bad)
    B=[matrix(n,cols(matrix(n, W[j].T.nullspace())))for j in reversed(range(q))];T=[frozenset(range(n))-R[j]for j in reversed(range(q))]
    actual={};chosen={};basis=[None]*n;units=[tuple(eye(n)[:,i])for i in range(n)]
    for i,j in product(range(1,m),range(1,q)):
        coords=(L[i]&T[j])-(L[i-1]|T[j-1]);P0=intersection(A[i],B[j]);assert P0.cols==len(L[i]&T[j])
        D=Sp()
        for (u,v),old in chosen.items():
            if u<=i and v<=j:
                for x in old:assert D.add(x)
        needed=len(coords);X=[];C=[]
        if prefer_units and needed:
            # Units can be used only in the actual intersection. They commute
            # with earlier chosen candidates, so each remains an exact gauge.
            Y=Sp()
            for x in cols(P0):assert Y.add(x)
            for z in units:
                Y0=Sp();Y0.R={k:v.copy()for k,v in Y.R.items()}
                if not Y0.add(z):C.append(z)
        C.extend(sorted(cols(P0),key=lambda x:(sum(bool(v)for v in x),tuple(abs(z)for z in x),x)))
        for x in C:
            if len(X)==needed:break
            if D.add(x):X.append(x)
        assert len(X)==needed
        chosen[i,j]=X
        for a,x in zip(sorted(coords),X,strict=True):basis[a]=x
    assert all(v is not None for v in basis)
    G=matrix(n,basis);assert G.det()!=0;H=G.inv()
    for V,I in zip(A,L,strict=True):
        Z=H*V;assert all(not Z[i,j]for i in range(n)if i not in I for j in range(Z.cols))
    for V,I in zip(W,R,strict=True):
        Z=G.T*V;assert all(not Z[i,j]for i in range(n)if i not in I for j in range(Z.cols))
    return G,dict(rank_checks=ranks,mismatches=[],support=sum(bool(x)for x in G),det=str(G.det()),nonempty_split_cells=sum(bool(a)for a in chosen.values()))

def demo():
    rr=Random(62052312);t0=time.monotonic();L=[]
    for n in range(3,10):
      for j in range(5):
        H=eye(n)
        for d in range(2*n):
            a,b=rr.sample(list(range(n)),2);H[:,a]+=rr.choice((-1,1))*H[:,b]
        X=list(range(n));Y=list(X);rr.shuffle(X);rr.shuffle(Y);V=[];W=[];I=[];J=[]
        for d,G,G0,A in ((X,H,V,I),(Y,H.inv().T,W,J)):
            for k in sorted(set(rr.sample(list(range(1,n)),min(n-1,3)))):
                G0.append([tuple(G[:,i])for i in d[:k]]);A.append(set(d[:k]))
        R,A=pack(n,V,I,W,J);assert R is not None;bad=0
        for k in range(n):
            U=[{(i+k)%n for i in z}for z in I] if k else I
            V0,B=pack(n,V,U,W,J,prefer_units=False)
            if V0 is None:bad+=1
        L.append(dict(n=n,i=j,random_source_support=sum(bool(a)for a in H),constructed_support=A['support'],rejected_mismatched_labelled_flags=bad,rank_checks=len(A['rank_checks'])))
    Q=dict(pairs=len(L),cases=L,seconds=time.monotonic()-t0,scope='relative positions of arbitrary two rational flags; exact necessary rank matrix and constructive sufficient simultaneous split')
    Path('B-EXACT-DUAL-FLAG-PACKING-PILOT.json').write_text(json.dumps(Q,indent=2)+'\n');print({k:v if k!='cases'else v[:4]for k,v in Q.items()},flush=True)
if __name__=='__main__':demo()
