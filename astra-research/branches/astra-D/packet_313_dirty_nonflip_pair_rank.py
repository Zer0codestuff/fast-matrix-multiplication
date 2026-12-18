"""Exact Schur minor certificate for rank of all 313 pair columns along the atom11 curve."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from collections import Counter
import math,json
import sympy as sp
from flint import nmod_mat,fmpq_mat,fmpq
import numpy as np
from packet_313_dirty_nonflip_family import pull,sc,score,rts
from packet_313_dirty_nonflip_contacts import affine,unit3
from audit_F_DPS201_reparam_local_diagonal import K,u,x,zero,one
from verify_tensor import read
p=65521

def fq(q):q=Q(q);return fmpq(q.numerator,q.denominator)
def qf(q):return Q(int(q.numer()),int(q.denom()))
def charts(v,n):
    V=affine(v)
    T0=[[Q(str(V[i].numer.get((k,),0)/V[i].denom.LC)) if i in V else Q(0) for i in range(n)] for k in (0,1)]
    c=math.lcm(*(x.denominator for r in T0 for x in r))
    return np.array([[int(t*c) for t in r] for r in T0],dtype=np.int64)
def modular(A):
    return nmod_mat(A.shape[0],A.shape[1],(A%p).ravel().tolist(),p)
def sel(A):
    Q,r=modular(A).rref()
    L=np.array([[int(Q[i,j]) for j in range(Q.ncols())] for i in range(r)],dtype=np.int64)
    J=[int(np.flatnonzero(row)[0]) for row in L]
    return J,L
def det(A):
    n=len(A);W=[list(x) for x in A];g=one;sg=1
    for k in range(n-1):
        j=next(i for i in range(k,n) if W[i][k])
        if j!=k:W[j],W[k]=W[k],W[j];sg=-sg
        q=W[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                W[i][j]=(q*W[i][j]-W[i][k]*W[k][j])/g
                assert not W[i][j] or W[i][j].denom.degree()==0
        g=q
    return sg*W[-1][-1]

def main():
    H,A,nz=pull()
    s,T,_,_,sha=read(Path('FMM-D13-313-35-dirty-scheme.json'));d=[s[k]*s[(k+1)%3] for k in range(3)]
    O=[]
    for axis in range(3):
        q,p0=(axis+1)%3,(axis+2)%3
        F=[]
        for j,(w,*G) in enumerate(T):
            if j in H['support']:continue
            R=[np.zeros(d[k],dtype=np.int64) for k in [q,p0]]
            for a,k in enumerate([q,p0]):
                for i,v in G[k]:R[a][i]=v
            F.append(np.outer(*R).ravel())
        F=np.array(F,dtype=np.int64)
        M=[]
        for R in A:
            x0,x1=charts(R[q],d[q]);y0,y1=charts(R[p0],d[p0])
            M.extend([np.outer(x0,y0).ravel(),(np.outer(x1,y0)+np.outer(x0,y1)).ravel(),np.outer(x1,y1).ravel()])
        M=np.array(M,dtype=np.int64)
        J,F0=sel(F);assert len(J)==len(F)
        R=(M-M[:,J]@F0)%p
        C,_=sel(R[::3,:]);assert len(C)==11
        # The exact rational elimination is one 302x302 solve against only 11 columns.
        K0=fmpq_mat(F.shape[0],len(J),F[:,J].ravel().tolist())
        RHS=fmpq_mat(F.shape[0],len(C),F[:,C].ravel().tolist())
        Y=K0.solve(RHS)
        Q0=fmpq_mat(len(M),len(C),M[:,C].ravel().tolist())-fmpq_mat(len(M),len(J),M[:,J].ravel().tolist())*Y
        B0=[[sum((K(qf(Q0[3*i+k,j]))*u**k for k in range(3)),zero) for j in range(len(C))] for i in range(11)]
        D=det(B0);assert D
        ts=rts(D.numer)
        print('axis',axis,'det degree',D.numer.degree(),'roots',sorted(ts),flush=True)
        tests=[]
        for t in sorted(ts):
            evsc=sc(A,t)
            if evsc is None:
                tests.append(dict(t=str(t),pole_or_lost_term=True));continue
            a,b=t.numerator,t.denominator
            N=M[::3]*b*b+M[1::3]*a*b+M[2::3]*a*a
            B=(N-N[:,J]@F0)%p
            got=modular(B).rank()
            tests.append(dict(t=str(t),Z1_3=unit3(1+t/2) is not None,modular_extended_pair_rank=len(J)+got))
        v=dict(axis=axis,num_fixed_terms=len(F),exact_generic_pair_rank=len(F)+11,const_coordinates=J,extra_coordinates=C,
               certifying_schur_determinant=str(D.as_expr()),degree=D.numer.degree(),exceptions=tests)
        O.append(v);print(v['exceptions'],flush=True)
        Path('packet_313_dirty_nonflip_pair_rank_result.json').write_text(json.dumps(dict(sha=sha,rows=O),indent=2)+'\n')
if __name__=='__main__':main()
