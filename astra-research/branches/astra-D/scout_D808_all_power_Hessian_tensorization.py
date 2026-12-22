#!/usr/bin/env python3
"""All-L exact small local block formula; NumPy exploratory L<=3 inertia."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from functools import reduce
from math import lcm
import numpy as np
import json, sys

# Reuse only raw published Strassen factors / tiny matrix functions.
exec(Path('verify_D787_output_coordinate_witness.py').read_text().split('r=[]')[0])
B=tuple(tuple(M(v) for v in x) for x in zip(U,V,C))
X=[M((1,0,0,1)) for _ in range(7)]+[M((0,1,1,0)),M((2,1,-1,-2)),M((-1,-2,2,1))]
S=M((Q(1),Q(1,2),Q(1,2),Q(1)))
SI=M((Q(4,3),-Q(2,3),-Q(2,3),Q(4,3)))
def p0(a,b):return sum(u*v for u,v in zip(flat(a),flat(b)))
def K(a,b):return p0(mm(mm(S,a),SI),b)
Y=[Q(x) for x in json.loads(Path('verify-D805-common-rotation-normal-split.json').read_text())['all_common_invariant_base_Y']]
E={(t,j,e,i):flat(mm(B[t][j],X[i]) if j==e else mm(X[i],B[t][j]))
   for t,e,i in product(range(7),range(3),range(10)) for j in (e,(e+1)%3) if i>=7 or i==t}
GG=[[K(w,w) for w in t] for t in B]
NL={}
def mat(e,f,j,k,qm):
    R=[[Q(0) for _ in range(10)] for __ in range(10)]
    for t in range(7):
        a,b,c=B[t]
        for u,v in product((t,7,8,9),repeat=2):
            A,E2=E[t,j,e,u],E[t,k,f,v]
            if j==k: q=K(M(A),M(E2))*GG[t][(j+1)%3]*GG[t][(j+2)%3]
            elif qm=='prod':
                z=3-j-k
                q=K(M(A),B[t][j])*K(M(E2),B[t][k])*GG[t][z]
            else:
                z=3-j-k
                T={j:A,k:E2,z:flat(B[t][z])}
                q=sum(x*y*w*yy for x,y,w,yy in zip((v for v in T[0] for _ in range(16)),
                    (v for _ in range(4) for v in T[1] for __ in range(4)),
                    T[2]*16,Y))
            R[u][v]+=q
    return R
for e,f in product(range(3),repeat=2):
    ll=[]
    for j,k in product((e,(e+1)%3),(f,(f+1)%3)):
        s=(-1)**((j==e)+(k==f))
        if j==k:ll.append((s,mat(e,f,j,k,'diag')))
        else:ll.extend([(2*s,mat(e,f,j,k,'prod')),(-s,mat(e,f,j,k,'norm'))])
    NL[e,f]=ll
def exp_exact_at(e,f,I,J):
    v=Q(0)
    for mul,R in NL[e,f]:
        rr=Q(mul)
        for i,j in zip(I,J):rr*=R[i][j]
        v+=rr
    return v
def indices(L,sector=None):
    vals=[(i,x) for i,x in enumerate(product(range(10),repeat=L)) if max(x)>=7 and (sector is None or x.count(9)%2==sector)]
    return [i for i,x in vals],[x for i,x in vals]
def full_float(L,sector=None):
    ind,_=indices(L,sector)
    A=np.empty((3*len(ind),3*len(ind)))
    for e,f in product(range(3),repeat=2):
        N=np.zeros((10**L,10**L))
        for c,R in NL[e,f]:N+=c*reduce(np.kron,[np.array(R,float)]*L)
        A[e*len(ind):(e+1)*len(ind),f*len(ind):(f+1)*len(ind)]=N[np.ix_(ind,ind)]
    assert np.max(np.abs(A-A.T))<1e-8
    return A
if __name__=='__main__':
    report={}
    for Ls in sys.argv[1:] or ['1','2','3']:
        L=int(Ls)
        A=full_float(L)
        T=indices(L)[1]
        null=[e*len(T)+i for e in range(3) for i,x in enumerate(T) if x.count(9)%2]
        diag=np.linalg.eigvalsh(A)
        sig=[int(np.count_nonzero(diag>1e-7)),int(np.count_nonzero(diag<-1e-7)),int(np.count_nonzero(np.abs(diag)<=1e-7))]
        r=dict(L=L,n=int(A.shape[0]),thresholded_inertia=sig,known_constant_Phi_skew_directions=len(null),
               skew_row_max=float(np.max(np.abs(A[null,:]))),min_eigen=float(diag[0]),
               min_eigen_nonzero=float(min(abs(v) for v in diag if abs(v)>1e-7)))
        print(json.dumps(r),flush=True)
        report[L]=r
    Path('scout-D808-all-power-Hessian-tensorization.json').write_text(json.dumps(report,indent=2)+'\n')
