"""Capabilities of the actual even square boundary and center packets."""
from itertools import product,combinations
from pathlib import Path
from fractions import Fraction as F
import sys,json,time
from sympy import Matrix
from flint import nmod_mat
from five_cut_transport import HERE,ROOT,construct
from edge_pair_collision_beam_open import canonical,delta,merge
from koszul_collision_packet_bounds import koszul,P
from math import comb
import numpy as np
p=Path(__file__).resolve().parent
def read(n):
    U=construct.read_lita(ROOT/'.local/ref/lita.py');U._check_dimension=lambda n:None;L=U._Lift(n);R={}
    Y=list(U._boundary_edges(L));assert len(Y)==26*(n//2)
    for i in range(n//2):R['boundary',i]=Y[26*i:26*i+26]
    R['center',n//2]=list(U._center(L))
    return R
def reduce(T):
    L=[[dict((j,F(v,a.denominator))for j,v in a.numerators.items())for a in x]for x in T]  # construct adapter provides exact sparse forms
    V=sorted(set().union(*(set(a)for x in L for a in x)))
    A=Matrix([[a.get(i,0)for i in V]for x in L for a in x]);R,piv=A.rref();Z=[]
    for x in L:Z.append(tuple(tuple(F(a.get(V[i],0))for i in piv)for a in x))
    return Z,len(piv),[V[i]for i in piv]
def ranks(T,n):
    V=canonical((F(1),*A)for A in T);Y=V
    while (A:=merge(Y))is not None:assert not delta(V,A);Y=A
    U=np.zeros((n,n,n),dtype=np.int64)
    def mod(x):return x.numerator*pow(x.denominator,-1,P)%P
    for w,*Z in V:
        K=[np.array([mod(x)for x in h],dtype=np.int64)for h in Z];U=(U+mod(w)*(np.multiply.outer(np.multiply.outer(K[0],K[1])%P,K[2])%P))%P
    ans=[]
    for k in (3,5,7):
        if k>n:continue
        L=np.random.default_rng(42).integers(0,P,(k,n),dtype=np.int64);A=(L@U.reshape(n,-1)%P).reshape(k,n,n)
        W=koszul(A,(k-1)//2);r=nmod_mat(W.tolist(),P).rank();s=comb(k-1,(k-1)//2)
        ans.append((k,r,s,(r+s-1)//s))
    return ans,len(Y)
def run(n):
    M=read(n);R=[]
    for (kind,i),T0 in sorted(M.items()):
        if kind=='boundary'and i>=4:continue
        T,z,V=reduce(T0);K,a=ranks(T,z)
        A=dict(kind=kind,i=i,n=n,span=z,tri_terms=len(T),after_pair=a,koszul=K,basis_idx=V,fac=[[[str(t)for t in V]for V in W]for W in T]);R.append(A)
        print({k:v for k,v in A.items()if k not in ('basis_idx','fac')},flush=True)
    (p/f'E68-even-boundary-and-center-packets-n{n}.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
