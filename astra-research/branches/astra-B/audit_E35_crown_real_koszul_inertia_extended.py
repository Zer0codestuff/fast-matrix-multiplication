"""Real inertia rank lower for symmetric crown (wedge order 2, each term (3,3))."""
from pathlib import Path
from itertools import product,combinations
from random import Random
from fractions import Fraction as F
import numpy as np
from flint import fmpq_mat,fmpq
import sys,time,json
from audit_E35_nested_cross_koszul import coeff
def sgn(g):return (-1)**sum(a>b for i,a in enumerate(g)for b in g[i+1:])
def build(l,p,seed):
    N,T=coeff(l,p);rng=Random(seed);P=np.asarray([[rng.randrange(-5,6)for i in range(N)]for j in range(5)],dtype=np.int64)
    A=list(combinations(range(5),2));J={v:i for i,v in enumerate(A)}
    E=np.zeros((5,len(A),len(A)),dtype=np.int64)
    for a in range(5):
        for i,k in enumerate(A):
            if a in k:continue
            u=tuple(i0 for i0 in range(5)if i0!=a and i0 not in k)
            E[a,J[u],i]=sgn((a,*k,*u))
    M=np.zeros((10*N,10*N),dtype=np.int64)
    for i,j,k,w in T:M[k::N,j::N]+=w*np.einsum('a,auv->uv',P[:,i],E)
    assert np.array_equal(M,M.T)
    return M,P
def inertia(A):
    A=[[fmpq(x)for x in R]for R in A];n=len(A);pos=neg=0;cert=[]
    while n:
        k=next((i for i in range(n)if A[i][i]),-1)
        if k>=0:
            s=A[k][k];pos+=int(s>0);neg+=int(s<0);cert.append(str(s))
            K=[i for i in range(n)if i!=k]
            A=[[A[i][j]-A[i][k]*A[j][k]/s for j in K]for i in K];n-=1
        else:
            ij=next(((i,j)for i,j in combinations(range(n),2)if A[i][j]),None)
            if ij is None:break
            x,y=ij;s=A[x][y];pos+=1;neg+=1;cert.append(['split',str(s)])
            K=[i for i in range(n)if i not in ij]
            A=[[A[i][j]-(A[i][x]*A[j][y]+A[i][y]*A[j][x])/s for j in K]for i in K];n-=2
    return (pos,neg,n),cert
def run():
    R=[];tt=time.monotonic()
    for l,p,tries in ((8,0,100),(9,0,500),(10,0,500),(11,0,100),(12,0,100)):
        cnt={};best=-1
        for z in range(tries):
            M,P=build(l,p,78912+l*1559+p*3501+z)
            V=np.linalg.eigvalsh(M.astype(float))
            E=(int(np.count_nonzero(V>1e-7)),int(np.count_nonzero(V<-1e-7)),int(np.count_nonzero(abs(V)<=1e-7)))
            if E in cnt:continue
            cnt[E]=z
            if max(E[:2])>best:
                best=max(E[:2]);G,C=inertia(M.tolist());assert G==E
                u=dict(l=l,p=p,seed=78912+l*1559+p*3501+z,inertia=G,rank_lower=(best+2)//3,pivot_sign_certificate=C,projection=P.tolist());R.append(u)
                Path('B-E35-CROWN-REAL-KOSZUL-INERTIA-EXTENDED.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
                print(l,p,z,G,u['rank_lower'],time.monotonic()-tt,flush=True)
            if not p and best>3*(3*l-1):break
        print('hist',l,p,cnt,time.monotonic()-tt,flush=True)
if __name__=='__main__':run()
