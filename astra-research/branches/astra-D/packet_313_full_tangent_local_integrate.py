"""Exact local compact formal charts of promising globally verified D13 directions."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from collections import defaultdict
import json,sys,math
from sympy import Matrix
from flint import fmpq_mat,fmpq
import numpy as np
from verify_tensor import read

def f(t):t=Q(t);return fmpq(t.numerator,t.denominator)
def ff(M):return fmpq_mat(M.rows,M.cols,[f(q) for q in M])
def record():
    A={}
    paths=[Path('packet_313_full_tangent_exact_replay3_result.txt.small'),*sorted(Path('.').glob('packet_313_extra_*_tangent_exact.txt'))]
    for path in paths:
        with path.open() as r:
            for t in r:
                if t.startswith('v '):
                    _,i,n,ds,u=t.split();A[int(i)]={}
                else:
                    j,k,p,a,b=map(int,t.split());A[int(i)].setdefault((j,k),{})[p]=Q(a,b)
    return A

def run(i,nmax):
    S,T,_,_,sha=read(Path('FMM-D13-313-35-dirty-scheme.json'))
    dims=[S[k]*S[(k+1)%3] for k in range(3)]
    H=record()[i];II=sorted({j for j,k in H})
    B0=[];B1=[]
    for j in II:
        r=T[j]
        B0.append([Matrix([dict(r[k+1]).get(i,0)*(r[0] if k==2 else 1) for i in range(dims[k])]) for k in range(3)])
        B1.append([Matrix([H.get((j,k),{}).get(i,0) for i in range(dims[k])]) for k in range(3)])
    C=[]
    for k in range(3):
        F=Matrix.hstack(*(r[k] for r in B0+B1))
        _,i0=F.rref();M=F[:,list(i0)]
        _,j0=M.T.rref();J=list(j0)
        E=M*M[J,:].inv()
        C.append((J,E))
    B0=[[r[k][C[k][0],:] for k in range(3)] for r in B0];B1=[[r[k][C[k][0],:] for k in range(3)] for r in B1]
    d=[x.rows for x in B0[0]];D=tuple(product(*(range(k) for k in d)))
    piv=[];base=[];delta=[]
    for U,V in zip(B0,B1):
        ps=[next(k for k,v in enumerate(u) if v) for u in U[:2]];piv.append(ps)
        a,b=[U[k][ps[k]] for k in range(2)]
        a1,b1=[V[k][ps[k]] for k in range(2)]
        z=[U[0]/a,U[1]/b,U[2]*a*b]
        w=[V[0]/a-z[0]*(a1/a),V[1]/b-z[1]*(b1/b),a*b*V[2]+(a1*b+a*b1)*U[2]]
        base.append([list(t) for t in z]);delta.append([list(t) for t in w])
    lay=[(i,k,j) for i,t in enumerate(base) for k,r in enumerate(t) for j in range(len(r)) if k==2 or j!=piv[i][k]]
    J=[]
    for j,k,i0 in lay:
        G=[v.copy() for v in base[j]]
        G[k]=[int(i0==q) for q in range(d[k])]
        J.append([G[0][a]*G[1][b]*G[2][c] for a,b,c in D])
    M=Matrix(J).T
    v=Matrix([delta[j][k][i0] for j,k,i0 in lay])
    assert M*v==Matrix.zeros(len(D),1)
    _,cols=M.rref();cols=list(cols)
    free=[j for j in range(len(lay)) if j not in cols]
    N=M[:,cols];_,rows=N.T.rref();rows=list(rows)
    X=ff(N[rows,:]).inv();Y=ff(N)
    p0=[lay[j] for j in free if v[j]]
    print('vector',i,'support',II,'dims',d,'compact J',len(lay),len(cols),'free with tangent',p0,flush=True)
    U=[[[f(x) for x in q] for q in z] for z in base];V=[[[f(x) for x in q] for q in z] for z in delta]
    F=[U,V]
    def tp(a,b,c):
        W=[fmpq(0)]*len(D)
        for t in range(len(II)):
            aa=a[t][0];bb=b[t][1];cc=c[t][2]
            for j,(u,v,w) in enumerate(D):
                if aa[u] and bb[v] and cc[w]:W[j]+=aa[u]*bb[v]*cc[w]
        return W
    quad=[sum(x) for x in zip(tp(V,V,U),tp(V,U,V),tp(U,V,V))];cubic=tp(V,V,V)
    linear=not any(quad) and not any(cubic)
    stop=None
    for z in range(2,nmax+1):
        if linear:break
        S1=[fmpq(0)]*len(D)
        for a,b in product(range(z),repeat=2):
            c=z-a-b
            if c<0 or c>=z:continue
            R=tp(F[a],F[b],F[c]);S1=[g-v for g,v in zip(S1,R)]
        v0=X*fmpq_mat(len(rows),1,[S1[j] for j in rows])
        N0=Y*v0
        if list(N0.entries())!=S1:
            stop=z;print('INCONSISTENCY',i,z,'equations',sum(a!=b for a,b in zip(N0.entries(),S1)),flush=True);break
        W=[[[fmpq(0)]*k for k in d] for j in II]
        for j,t in zip(cols,v0.entries()):
            a,b,c=lay[j];W[a][b][c]=t
        F.append(W)
        print('order',z,'maxden',max(int(x.denom()) for x in v0.entries()),'maxnum',max(abs(int(x.numer())) for x in v0.entries()),flush=True)
    Q0=dict(sha=sha,global_vector=i,support=II,compact_chart_dims=d,jacobian_vars=len(lay),jacobian_rank=len(cols),mode_chart=[[j,[[str(v) for v in r] for r in E.tolist()]] for j,E in C],
            order=len(F)-1,formal_obstruction=stop,affine_exact=linear,baseline_quad_nnz=sum(bool(t) for t in quad),
            baseline_cubic_nnz=sum(bool(t) for t in cubic),full_coeff_series=[[[list(map(str,f)) for f in g] for g in r] for r in F])
    Path(f'packet_313_full_tangent_local_{i}_formal_result.json').write_text(json.dumps(Q0,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 12)
