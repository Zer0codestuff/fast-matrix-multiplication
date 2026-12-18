"""Integrate the all-dirty 11-slot D13 direction in a fixed-B compact chart."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import json,sys
import sympy as sp
from sympy import Matrix
from flint import fmpq_mat,fmpq
import numpy as np
from verify_tensor import read

def txt(v):return str(v)
def fq(q):q=Q(q);return fmpq(q.numerator,q.denominator)
def sq(q):return sp.Rational(int(q.numerator),int(q.denominator))
def ff(M):return fmpq_mat(M.rows,M.cols,[fq(z) for z in M])
def run(nmax):
    sh,T,_,_,sha=read(Path('FMM-D13-313-35-dirty-scheme.json'))
    dims=tuple(sh[i]*sh[(i+1)%3] for i in range(3))
    D=json.load(open('packet_313_sparse_jacobian_dirty_exact_result.json'))['directions'][2]
    ind=sorted({i for i,k,f in D['factors']})
    T0=[[Matrix([dict(T[i][1+k]).get(j,0) for j in range(dims[k])]) for k in range(3)] for i in ind]
    BC=[]
    for k in range(3):
        F=Matrix.hstack(*(r[k] for r in T0))
        _,i=F.rref();C=F[:,list(i)]
        _,j=C.T.rref();R=C[list(j),:]
        E=C*R.inv()
        BC.append((list(j),E))
    base=[]
    for i,T0i in zip(ind,T0):
        A,B,C=[v[BC[k][0],:] for k,v in enumerate(T0i)]
        p=next(j for j,v in enumerate(A) if v);w=A[p]
        assert T[i][0]==Q(1,3)
        base.append([list(A/w),list(B),list(C*w)])
    d=tuple(len(a) for a in base[0]);positions=list(product(*(range(k) for k in d)))
    layout=[(j,k,i) for j,F in enumerate(base) for k,u in enumerate(F) if k!=1 for i in range(len(u)) if k!=0 or i!=next(h for h,v in enumerate(u) if v)]
    J=[]
    for j,k,i in layout:
        r=[v.copy() for v in base[j]];r[k]=[int(z==i) for z in range(d[k])]
        J.append([r[0][a]*r[1][b]*r[2][c] for a,b,c in positions])
    M=Matrix(J).T;N=M.nullspace();assert len(N)==1
    v=N[0];k0=next(i for i,t in enumerate(v) if t);v=v/v[k0]
    names=[i for i in range(len(layout)) if i!=k0]
    A=M[:,names];_,rows=A.T.rref();rows=list(rows);assert len(rows)==len(layout)-1
    X=ff(A[rows,:]).inv()
    Y=ff(A)
    W0=[[[fq(u) for u in g] for g in t] for t in base]
    print('dimensions',d,'terms',ind,'chart',len(layout),'rank',len(rows),'parameter',layout[k0],flush=True)
    S=[W0]
    def into(z):
        W=[[[fmpq(0)]*k for k in d] for j in ind]
        for (j,k,i),u in zip(layout,z):W[j][k][i]=u
        return W
    S.append(into([fq(u) for u in v]))
    def conv(A,C,base):
        W=[fmpq(0)]*len(positions)
        for j in range(len(ind)):
            ca=A[j][0];cc=C[j][2];bb=base[j][1]
            for i,(a,b,c) in enumerate(positions):
                if ca[a] and bb[b] and cc[c]:W[i]+=ca[a]*bb[b]*cc[c]
        return W
    for z in range(2,nmax+1):
        RHS=[fmpq(0)]*len(positions)
        for i in range(1,z):
            b=conv(S[i],S[z-i],S[0])
            RHS=[s-t for s,t in zip(RHS,b)]
        u=X*fmpq_mat(len(rows),1,[RHS[i] for i in rows])
        z0=Y*u
        if list(z0.entries())!=RHS:
            bad=[i for i,(a,b) in enumerate(zip(z0.entries(),RHS)) if a!=b]
            print('obstruction',z,len(bad),bad[:10],flush=True)
            break
        w=list(u.entries());w.insert(k0,fmpq(0));S.append(into(w))
        print('order',z,'max denom',max(int(x.denom()) for x in w),'max num',max(abs(int(x.numer())) for x in w),flush=True)
    obj=dict(source_sha=sha,support=ind,chart_dims=d,jacobian_variables=len(layout),jacobian_rank=len(rows),parameter=layout[k0],order=len(S)-1,
             basis_coordinates=[(i,[[str(v) for v in row] for row in e.tolist()]) for i,e in BC],
             full_coeff_series=[[[list(map(str,g)) for g in t] for t in s] for s in S])
    Path('packet_313_dirty_nonflip_formal_result.json').write_text(json.dumps(obj,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 18)
