"""Numerical modular sieve for 4–5 exact DPS201 parameters."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from flint import nmod_mat
from scout_DPS48_mixed_intertwiner import load
from scout_DPS48_transported_pair_mixing import compose,chart,rank
from scout_DPS48_F37_curve_arithmetic import ref,values
import json,time,sys
p=65521
def fm(z):return z.numerator*pow(z.denominator,-1,p)%p
def oo(z,dim=16):
    return [int(i==z)for i in range(dim)]
def rref(T):
    S=nmod_mat(T,p);return S.rref()
def target(a,b,y):
    W=[[0]*16 for _ in range(256)]
    for i,j,k in product(range(4),repeat=3):
        q=[4*i+j,4*j+k,4*i+k]
        W[16*q[a]+q[b]][q[y]]=1
    return W
def free(A,B,a,b,c):
    M=[[u[i]*v[j]%p for u,v in zip(A,B,strict=True)]+R for (i,j),R in zip(product(range(16),repeat=2),target(a,b,c),strict=True)]
    H,r=rref(M)
    if r!=48:return r,None
    return r,[[int(H[i,48+k])for k in range(16)]for i in range(48)]
def mvalue(W,t):return [[list(map(fm,U))for U in R]for R in values(W,t)]
def adj_mod(A,B,a,b,k):
    M=[[u[i]*v[j]%p for u,v in zip(A,B,strict=True)]for i,j in product(range(16),repeat=2)]
    # Only for independent native pair legs, not product-resolved outputs.
    return nmod_mat([R+T for R,T in zip(M,target(a,b,k),strict=True)],p).rank()
def plus(x,y,z):
    return [[(a+b-c)%p for a,b,c in zip(A,B,C,strict=True)]for A,B,C in zip(x,y,z,strict=True)]

def main():
    H=list(load());name,W=H[4];E={q['candidate']:q for q in json.loads(Path('DPS48-EXACT-AMBIENT-SYMMETRIES102.json').read_bytes())if q.get('exact')}
    J=chart()
    A0=s0=compose(W,E[8]);A1=s1=compose(W,E[11]);B0=W;B1=compose(A1,E[8]);B2=compose(A1,E[11]);B3=compose(A0,E[11])
    curves=[A0,A1,B0,B1,B2,B3]
    R0=[list(map(str,J(q)))for q in curves]
    print('rays',R0,flush=True)
    F0=mvalue(W,F(0));M=[]
    for s,t in ((F(2,7),F(1,3)),(F(1,3),F(2,7)),(F(-1,4),F(-1,3))):
        V=[mvalue(q,s)for q in curves];U=[mvalue(q,t)for q in curves]
        S=[]
        for i,j in [(0,1),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]:
            k=0 if i<2 else 1;l=1-k
            assert V[i][k]==U[j][k]==F0[k]
            C=plus(V[i][2],U[j][2],F0[2])
            r,X=free(V[i][k],C,k,2,l)
            # If possible, compose this two-parameter same-leg plane with
            # every single lead that is independently fixed on opposite leg.
            ranks=[]
            if X is not None:
                for q in (range(2,6)if i<2 else range(2)):
                    Y=V[q][k]
                    ranks.append((q,adj_mod(Y,X,k,l,2)))
            S.append(dict(curves=(i,j),rank=r,next=ranks))
        E0=dict(s=str(s),t=str(t),test=S)
        print(E0,flush=True);M.append(E0)
    Path('DPS48-FOUR-AND-FIVE-PARAM-SCOUT.json').write_text(json.dumps(dict(rays=R0,samples=M),indent=2)+'\n')
if __name__=='__main__':main()
