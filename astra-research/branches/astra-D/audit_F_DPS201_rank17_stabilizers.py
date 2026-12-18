"""Reconstruct local and ambient rational stabilizers at DPS201's integer residual."""
from collections import Counter
from itertools import product
from pathlib import Path
from fractions import Fraction as Q
import json,math
from flint import fmpz_mat
import numpy as np
from sympy import Matrix, Rational, symbols, factor
from audit_F_DPS201_rank17_tangent import T,mod
from packet_18_exact_segre_locus import reconstruct
from packet_18_saturated_segre_lifts import smith

def rat(a):a=Q(a);return Rational(int(a.numerator),int(a.denominator))

def solve(R,V):
    d=math.lcm(*(x.denominator for x in V))
    A=[list(map(int,np.r_[r,int(t*d)])) for r,t in zip(R,V)]
    mat=fmpz_mat(len(R),len(R[0])+1,[x for r in A for x in r])
    K,p,r=mat.rref()
    ret=[Q(0)]*len(R[0]);free=len(ret)-r
    for i in range(r):
        j=next(j for j in range(len(ret)+1) if K[i,j])
        if j==len(ret):return None,free+1
        ret[j]=Q(int(K[i,len(ret)]),int(p)*d)
    assert all(sum(x*y for x,y in zip(r,ret))==v for r,v in zip(R,V))
    return ret,free

def charts(A,indices,j):
    M=Matrix([A[i][j] for i in indices]);r=M.rank()
    s,B,C=smith(M.T.tolist());assert len(s)==r
    E=Matrix(B)
    _,r0=E.rref();r0=list(r0);U=E[:,r0].inv()
    def f(t):
        h=Matrix(1,r,[rat(t[i]) for i in r0])*U
        if h*E!=Matrix(1,len(t),[rat(v) for v in t]):return None
        return [Q(z) for z in h]
    return E,f

def apply_chart(A,B,ind):
    C=[charts(A,ind,k) for k in range(3)]
    A0=[[f(A[i][k]) for k,(E,f) in enumerate(C)] for i in ind]
    B0=[[f(B[i][k]) for k,(E,f) in enumerate(C)] for i in ind]
    return C,A0,B0

def chart_system(A,B,d):
    m0=len(A)
    off=[0,d[0]**2,d[0]**2+d[1]**2];s=sum(k*k for k in d)
    U=[];V=[]
    for i in range(m0):
        for k,r in enumerate(d):
            for j in range(r):
                R=np.zeros(s+2*m0,dtype=np.int64)
                R[off[k]+j*r:off[k]+(j+1)*r]=np.asarray(A[i][k],dtype=np.int64)
                if k<2:R[s+2*i+k]=-A[i][k][j]
                else:R[s+2*i:s+2*i+2]=A[i][2][j]
                U.append(R);V.append(B[i][k][j])
    return U,V,off

def run():
    N=len(T)
    A=[[list(map(int,g)) if k!=2 else [int(w*x) for x in g] for k,g in enumerate(row)] for w,*row in T]
    L=json.load(open('audit_F_DPS201_rank17_tangent_result.json'))['extra_tangent_witnesses_mod_prime']
    O=[]
    for j,S in enumerate(L):
        V=[[ [Q(0)]*8 for k in range(3)] for i in T]
        ind=sorted({i for (i,k,h),q in S})
        for (i,k,h),n in S:
            q=reconstruct(n,mod);assert q is not None
            V[i][k][h]=Q(q)
        if j==3:
            d=(8,8,8);A0=A;B0=V;C=[(Matrix.eye(8),None)]*3;ind=list(range(N))
        else:
            C,A0,B0=apply_chart(A,V,ind);d=tuple(U.rows for U,f in C)
        assert all(w.denominator==1 for t in A0 for f in t for w in f)
        if any(z is None for b in B0 for z in b):
            out=dict(direction=j,local_support=ind,ambient_rank=d,exits_local_factor_spans=True)
        else:
            S0,S1,off=chart_system(A0,B0,d)
            solution,free=solve(S0,S1)
            out=dict(direction=j,local_support=ind,ambient_rank=d,in_stabilizer_lie_algebra=solution is not None,gauge_freedom=free)
            if solution is not None:
                M=[Matrix(r,r,[rat(u) for u in solution[off[k]:off[k]+r*r]]) for k,r in enumerate(d)]
                out['generators']=[[[str(x) for x in row] for row in q.tolist()] for q in M]
                out['spectra']=[str(factor(q.charpoly().as_expr())) for q in M]
                out['local_basis_E']=[[[str(x) for x in row] for row in q.tolist()] for q,f in C]
        O.append(out);print({k:v for k,v in out.items() if k not in ('generators','local_basis_E')},flush=True)
    Path('audit_F_DPS201_rank17_stabilizers_result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run()
