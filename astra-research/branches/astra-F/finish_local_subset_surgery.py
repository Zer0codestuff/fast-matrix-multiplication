#!/usr/bin/env python3
"""Close more small local cases with exact determinant identities and rank-one matrix-space tests."""
from local_subset_surgery import rank_pivots
from matrix_slice_view import null_basis
from fractions import Fraction as F
from math import gcd,lcm
from collections import defaultdict, Counter
from itertools import product
import json,numpy as np
from pathlib import Path


def det(X):
    m=len(X);B=[list(map(F,r)) for r in X];v=F(1)
    for i in range(m):
        j=next((k for k in range(i,m) if B[k][i]),None)
        if j is None:return 0
        if j!=i:B[i],B[j]=B[j],B[i];v=-v
        g=B[i][i];v*=g
        for k in range(i+1,m):
            c=B[k][i]/g
            if c:B[k]=[x-c*y for x,y in zip(B[k],B[i])]
    assert v.denominator==1
    return int(v)


def poly_times_linear(P,v):
    O=defaultdict(int)
    for a,c in P.items():
        for i,k in enumerate(v):
            if k:O[tuple(sorted((*a,i)))]+=c*k
    return {k:x for k,x in O.items() if x}


def cauchy(U,V,W):
    s=len(U);O=defaultdict(int)
    for skip in range(s):
        I=[l for l in range(s) if l!=skip]
        a=det([U[i] for i in I])*det([V[i] for i in I])
        if not a:continue
        P={():a}
        for i in I:P=poly_times_linear(P,W[i])
        for k,x in P.items():O[k]+=x
    return {k:v for k,v in O.items() if v}


def rankq(V):
    basis={};deps=[]
    for i,x in enumerate(V):
        row={j:F(a) for j,a in enumerate(x) if a};d={i:F(1)}
        while row:
            h=max(row);p=row[h]
            if h not in basis:
                basis[h]=({k:w/p for k,w in row.items()},{k:w/p for k,w in d.items()});break
            u,v=basis[h]
            for k,c in u.items():
                b=row.get(k,0)-p*c
                if b:row[k]=b
                else:row.pop(k,None)
            for k,c in v.items():
                b=d.get(k,0)-p*c
                if b:d[k]=b
                else:d.pop(k,None)
        if not row:
            R=lcm(*(x.denominator for x in d.values()))
            out=[int(d.get(i,0)*R) for i in range(len(V))]
            H=gcd(*out);deps.append([x//H for x in out])
    return len(basis),deps


def project(P,p):
    # Projection covectors killing the given integer vectors; only used if the
    # equations have equal ranks over Q and F_p, so the chosen basis lifts over Z_(p).
    if not P:return np.eye(16,dtype=np.int64)
    rk,_=rankq(P)
    A=np.array(P,dtype=np.int64)%p;n,m=A.shape;t=0;inds=[]
    for i in range(16):
        rows=np.flatnonzero(A[t:,i]);
        if not len(rows):continue
        j=t+int(rows[0]);A[[j,t]]=A[[t,j]];A[t]=A[t]*pow(int(A[t,i]),-1,p)%p
        keep=A[:,i].copy();keep[t]=0;A=(A-keep[:,None]*A[t])%p
        inds.append(i);t+=1
        if t==n:break
    if rk!=t:return None
    res=[]
    for j in range(16):
        if j in inds:continue
        v=np.zeros(16,dtype=np.int64);v[j]=1
        for x,i in enumerate(inds):v[i]=-A[x,j]%p
        res.append(v)
    return np.array(res)


def detects(active_mats,coeffs,p):
    # Test rank >=2 for each matrix using at most one pivot and one rank-1 residual.
    Cs=np.einsum('tc,cij->tij',coeffs,active_mats)%p
    good=np.zeros(len(Cs),dtype=bool)
    for i in range(Cs.shape[1]):
        for j in range(Cs.shape[2]):
            idx=np.flatnonzero((Cs[:,i,j]!=0)&(~good))
            if not len(idx):continue
            M=Cs[idx];D=(M[:,i,j,None,None]*M-M[:,:,j,None]*M[:,None,i,:])%p
            good[idx]=np.any(D!=0,axis=(1,2))
    return good


def exclude_rank_one(U,V,W,axis,p):
    s=len(U);rk,D=rankq(U)
    if rk!=s-1:return None
    d=D[0];A=[i for i in range(s) if d[i]];Z=[i for i in range(s) if not d[i]]
    j=next(i for i in A if d[i]%p);I=[i for i in A if i!=j]
    C=[]
    for v in product(range(p),repeat=len(I)):
        if not any(v):continue
        h=next(x for x in v if x)
        if h!=1:continue # one representative of every line in the hyperplane
        w=dict(zip(I,v));w[j]=(-sum(d[i]*x for i,x in zip(I,v))*pow(d[j],-1,p))%p
        C.append([w[i] for i in A])
    coeffs=np.array(C,dtype=np.int64);parts=[]
    for t in range(1<<len(Z)):
        P=project([V[z] for i,z in enumerate(Z) if t>>i&1],p)
        Q=project([W[z] for i,z in enumerate(Z) if not (t>>i&1)],p)
        if P is None or Q is None or len(P)<2 or len(Q)<2:continue
        mats=[np.outer(P@np.array(V[i]),Q@np.array(W[i]))%p for i in A]
        ids=detects(np.array(mats),coeffs,p)
        if not ids.any():continue
        parts.append(t);coeffs=coeffs[~ids]
        if not len(coeffs):return {'axis':axis,'prime':p,'relation':d,'projection_partitions':parts}
    return None


def main():
    T=json.loads(Path('at50_integer_factors.json').read_text())['terms'];D=json.loads(Path('at50_local_subset_judgments.json').read_text());rr=[]
    for rec in D['records']:
        S=rec['ids'];r=len(S)-1
        if rec['verdict']=='noncommuting':continue
        U=[[T[i][m] for i in S] for m in range(3)];piv=[rank_pivots(x,101) for x in U]
        closed=False
        for k in range(3):
            i,j=(k+1)%3,(k+2)%3
            if len(piv[i])!=r or len(piv[j])!=r:continue
            A=[[x[m] for m in piv[i]] for x in U[i]];B=[[x[m] for m in piv[j]] for x in U[j]]
            P=cauchy(A,B,U[k]);
            if not P:
                rr.append({'ids':S,'verdict':'identically_singular','axes':[i,j,k],'projection':[piv[i],piv[j]]});closed=True;break
        if closed:continue
        for k in range(3):
            if len(piv[k])!=r:continue
            hit=None
            for p in (3,5,7):
                hit=exclude_rank_one(U[k],U[(k+1)%3],U[(k+2)%3],k,p)
                if hit:break
            if hit:
                rr.append({'ids':S,'verdict':'rank_one_family_cannot_span',**hit});closed=True;break
        if not closed:rr.append({'ids':S,'verdict':'unresolved','ranks':[len(x) for x in piv]})
    print(Counter(r['verdict'] for r in rr))
    Path('at50_local_subset_finish.json').write_text(json.dumps({'records':rr},indent=2)+'\n')
if __name__=='__main__':main()
