"""Transport B-lock exact DPS pencil to A-lock; test independent A/B leads."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import product
from flint import fmpq,fmpq_poly,nmod_mat,fmpq_mat
from scout_DPS48_mixed_intertwiner import load
from replay_DPS48_fixed_leg_linear_lead import fq,rat
from construct_DPS48_second_mixed_surface import lcm
from construct_DPS48_two_parameter_surface import mat,vec
from scout_DPS48_F37_curve_arithmetic import ref,values
from reconstruct_DPS48_full_tangent import get_data,physical
from scout_DPS48_partial_stabilizer import solve
from slp_tools import tensor_ok
import json,time,sys

def tr(V):return [V[4*(i%4)+i//4]for i in range(16)]
def compose(W,E):
    pp=E['perm'];P=[mat(M)for M in E['matrices']];Z=[None]*48;W0=[T[:2]+[tr(T[2])] for T in W]
    for r,U in enumerate(W0):
        i=E['slot_permutation'][r];X=[]
        for a,b in enumerate(pp):
            Y=tr(U[b])if E['transpose'] else U[b]
            G=fmpq_poly([1]);R=[(fq(f),fq(g))for f,g in Y]
            for f,g in R:
                if f:G=lcm(G,g)
            Q=[f*(G//g)if f else f for f,g in R]
            H=[sum((P[a][j,k]*q for k,q in enumerate(Q)if P[a][j,k] and q),fmpq_poly())for j in range(16)]
            if a==2:H=tr(H)
            k=next(k for k,w in enumerate(ref[a][i])if w);g=H[k][0]/G[0]
            ratio=fmpq(ref[a][i][k].numerator,ref[a][i][k].denominator)/g
            assert all(H[k][0]*ratio==G[0]*fmpq(v.numerator,v.denominator)for k,v in enumerate(ref[a][i]))
            X.append([rat(h*ratio,G)for h in H])
        Z[i]=X
    assert values(Z,F(0))==ref
    return Z
def d1(W):
    out=[]
    for a in range(3):
        for r in range(48):
            for f,g in W[r][a]:
                u=(f[1]if len(f)>1 else F(0))if f else F(0);v=g[1]if len(g)>1 else F(0);out.append((u-(f[0]/g[0])*v)/g[0]if f else F(0))
    return out

def chart():
    U,D=get_data('201');J=json.loads(Path('DPS48-FULL-TANGENT-201-EXACT-QUOTIENT.json').read_bytes());L=J['chart_fixed_indices']
    _,G,_=physical(U)
    B=[{int(i):F(v)for i,v in V}for V in J['vectors']]
    piv=[]
    for i,V in enumerate(B):
        piv.append(next(k for k in V if all(k not in W for j,W in enumerate(B)if j!=i)))
    # Basis free columns are correctly determined from the stored exact minor.
    import numpy as np
    H=np.load('DPS48-FULL-JACOBIAN-INVERSE-201-p65521.npz');K=sorted(set(range(2304))-set(L)-set(map(int,H['cols'])))
    assert len(K)==10
    N=mat([[V.get(i,0)for V in B]for i in K]);S=mat([[G[j][i]for j in range(len(G))]for i in L])
    def normalize(W):
        U=mat([[D*v]for v in d1(W)])
        H,_=solve(S.tolist(),[[U[i,0]]for i in L])
        M=U-mat(list(zip(*G,strict=True)))*H.transpose()
        C=N.inv()*fmpq_mat([[M[i,0]]for i in K])
        assert all(M[i,0]==sum((C[j,0]*fmpq(v.numerator,v.denominator)for j,V in enumerate(B)if (v:=V.get(i,F(0)))),fmpq(0))for i in range(2304))
        return vec(C)
    return normalize

def rank(A,B):
    p=65521;M=[]
    def f(x):return x.numerator*pow(x.denominator,-1,p)%p
    A=[[f(x)for x in V]for V in A];B=[[f(x)for x in V]for V in B]
    for i,j in product(range(16),repeat=2):
        X=[a[i]*b[j]%p for a,b in zip(A,B,strict=True)]+[int(i%4==j//4 and k==4*(i//4)+j%4)for k in range(16)]
        M.append(X)
    return nmod_mat(M,p).rank()

def main():
    H=list(load());name,W=H[4];norm=chart()
    Q=json.loads(Path('DPS48-EXACT-AMBIENT-SYMMETRIES102.json').read_bytes());N=[q for q in Q if q.get('exact')]
    E0=norm(W);print('original ray',list(map(str,E0)),flush=True);S=[]
    for E in N:
        V=compose(W,E);ray=norm(V);N0=[]
        for s,t in ((F(0),F(2,7)),(F(2,7),F(0)),(F(2,7),F(1,3)),(F(1,3),F(2,7)),(F(-1,4),F(-1,3))):
            A=values(W,s);B=values(V,t)
            assert A[1]==ref[1] and B[0]==ref[0]
            N0.append(rank(A[0],B[1]))
        D=dict(auto=E['candidate'],tangent=list(map(str,ray)),pair_ranks=N0)
        if max(N0)==48:
            D['curve']=V
        S.append(D);print({a:b for a,b in D.items()if a!='curve'},flush=True)
        Path('DPS48-TRANSPORTED-PAIR-MIXING.json').write_text(json.dumps(S,indent=2,default=str)+'\n')
if __name__=='__main__':main()
