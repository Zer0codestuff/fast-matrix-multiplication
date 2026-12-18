"""Exact coefficient audit of balanced specialization in Pass's triangular degeneration."""
from itertools import product
from pathlib import Path
import math,json
import numpy as np

def conv(a,b):
    x=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b):x[i+j]+=c*d
    return x
def basis(n,i):return [int(j==i) for j in range(n)]
def add(row,vec,shift=0,coeff=1):
    for i,z in enumerate(vec):
        if z:row[i+shift]+=coeff*z
def gadget(a,b,c,t):
    s=a+b-1;assert c*t>=s+b; R=b*(c+1)+s;L=s*(c+1)+b
    F0=np.zeros((a,L,R),dtype=np.int16);E=np.zeros_like(F0)
    for u,q in product(range(a),range(R)):
        A=basis(a,u);X=basis(R,q);P=[X[j*b:(j+1)*b] for j in range(c+1)];Q=X[(c+1)*b:]
        for j in range(c+1): F0[u,j*s:(j+1)*s,q]=conv(A,P[j])
        F0[u,(c+1)*s:,q]=conv(A,Q)[a-1:a-1+b]
        blocks=[(Q[j*t:(j+1)*t]+[0]*t)[:t] for j in range(c)]
        W=[]
        for j in range(c):
            z=[0]*(b+t)
            add(z,P[j]);add(z,P[j+1],t,-1);add(z,blocks[j],b)
            W.append(conv(A,z))
        S=[0]*(s+c*t)
        for j,w in enumerate(W):add(S,w,j*t)
        Z=S[:s];err=[*Z]
        for j in range(c):
            # Compare at ε=1; this independently executes the published recurrence.
            x=([*Z]+[0]*t)
            add(x,W[j],0,-1)
            Z=x[t:t+s]
            err.extend(Z)
        err.extend(S[s:s+b])
        E[u,:,q]=err
    err=E-F0
    mask=(np.arange(L)[:,None]<s*(c+1))&(np.arange(R)[None,:]>=b*(c+1))
    assert np.all(err[:,~mask]==0) and np.any(err)
    # Under fixed left transpose and reversal, each Full block becomes the Mid block.
    for u in range(a):
        F=F0[u,:s,:b];M=F0[u,-b:,-s:]
        assert np.array_equal(F.T,M[::-1,::-1])
    degin=[1]*(b*(c+1))+[0]*s
    degout=[1]*(s*(c+1))+[0]*b
    dual=E.transpose(0,2,1);idealdual=F0.transpose(0,2,1)
    di=[1-x for x in degout];do=[1-x for x in degin]
    du=dual-idealdual
    assert np.any(du)
    assert np.all(du[:, np.array(do)[:,None]<=np.array(di)[None,:]]==0)
    return dict(a=a,b=b,c=c,t=t,off_diagonal_nonzeros=int(np.count_nonzero(err))),E,F0,degin,degout,dual,idealdual,di,do

def pair_audit(a,b,c,t):
    z,E,F,xi,yi,D,G,xj,yj=gadget(a,b,c,t)
    ii=np.array([i+j==1 for i,j in product(xi,xj)])
    jj=np.array([i+j==1 for i,j in product(yi,yj)])
    aa=0;bad=0;nonzero=0
    for A,B,H,I in [(E[i],D[j],F[i],G[j]) for i,j in product(range(a),repeat=2)]:
        diff=np.kron(A,B)-np.kron(H,I)
        nonzero+=int(np.count_nonzero(diff))
        bad+=int(np.count_nonzero(diff[np.ix_(jj,ii)]));aa+=int(sum(ii))*int(sum(jj))
    assert not bad and nonzero
    z.update(checked_balanced_coefficients=aa,off_projection_nonzero_errors=nonzero,
             balanced_input_count=int(sum(ii)),balanced_output_count=int(sum(jj)),balanced_errors=bad)
    return z
R=[pair_audit(a,b,c,t) for a,b,c,t in [(1,2,2,2),(2,2,2,3),(3,2,3,2),(2,3,2,4),(3,3,2,4)]]
with Path('audit_C07_balanced_result.json').open('x') as q:json.dump(R,q,indent=2);q.write('\n')
print(json.dumps(R))
