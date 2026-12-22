"""Find the smallest exact constructive holes among six active-four packages.
Rank-valid rational clean pins and small exact Koszul flattenings only.
"""
from pathlib import Path
import collections as co,itertools as it,functools,json,random
from fractions import Fraction as Q
from flint import fmpq as F,fmpq_mat as M
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1245_portal_jet_rank_cleanup import tensor
def pack(X):
 P=[pivots(A[h]for A in X)for h in range(3)]
 J=[list(p)for p in P]
 # Restriction to pivot coordinates is injective on the marginal.
 Y=[[{j:U[h][i]for j,i in enumerate(J[h])if i in U[h]}for h in range(3)]for U in X]
 return Y
def flat(X):
 G=[co.defaultdict(dict)for _ in range(3)]
 for (i,j,k),v in tensor(X).items():
    G[0][i][j,k]=v;G[1][j][k,i]=v;G[2][k][i,j]=v
 return [len(pivots(list(W.values())))for W in G]
def koszul(X,n):
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3
    d=tuple(max(max(U[j],default=-1)for U in X)+1 for j in (h,a,b))
    # Deterministic coordinate triads, and all 4/5-dimensional pencils if small.
    H=min(5,d[0])
    for m in range(3,H+1):
     p=1 if m<5 else 2
     choose=__import__('math').comb(m-1,p)
     C=list(it.combinations(range(m),p));D=list(it.combinations(range(m),p+1));di={J:i for i,J in enumerate(D)}
     for I in it.combinations(range(d[0]),m):
       K=M(len(D)*d[2],len(C)*d[1])
       for U in X:
          for k,i in enumerate(I):
            if i not in U[h]:continue
            for j,V in enumerate(C):
               if k in V:continue
               t=di[tuple(sorted((*V,k)))];u=F(str(U[h][i]))*(-1)**sum(v<k for v in V)
               for s,y in U[a].items():
                 for r,z in U[b].items():K[t*d[2]+r,j*d[1]+s]+=u*F(str(y*z))
       r=K.rank()
       if r>choose*(n-1):return dict(h=h,p=p,I=I,rank=r,per=choose)
 return None
def prove(V,J,jobs):
 P=[tuple(V[i][h]for i in J)for h in range(3)]
 n=len(J)
 @functools.lru_cache(maxsize=None)
 def dfs(I,K):
    if not I:return dict()
    B=[pivots(P[h][i]for i in K[h])for h in range(3)]
    X=[{i:residue(P[h][i],B[h])for i in I}for h in range(3)]
    if not all(X[h][i]for h in range(3)for i in I):return None
    if len(I)==1:return dict()
    Pn=list(I)
    Vk=pack([[X[h][i]for h in range(3)]for i in I])
    Fk=flat(Vk)
    if max(Fk)==len(I):return dict(flat=Fk,I=I)
    opt=[]
    for h in range(3):
       r=len(pivots(X[h].values()))
       # Exact full marginal rank equality supplies many obvious pins.
       for i in I:
          O=tuple(j for j in I if j!=i)
          if r!=len(I) and len(pivots(X[h][j]for j in O))==r:continue
          for g in range(3):
             if g==h:continue
             K0=tuple(tuple(sorted((*K[j],i)))if j==g else K[j]for j in range(3))
             opt.append((i,h,g,O,K0))
    for i,h,g,O,K0 in opt:
       z=dfs(O,K0)
       if z is not None:return dict(pin=[i,h,g],next=z)
    key=tuple(tuple(tuple(W.items())for W in U)for U in Vk)
    if key not in jobs:jobs[key]=koszul(Vk,len(I))
    if jobs[key] is not None:return dict(koszul=jobs[key],I=I)
    return None
 K=((),(),());return dfs(tuple(range(n)),K)
def main():
 P=json.loads(Path('FMM-A1707-six-four-anchor-small-joint-packages-result.json').read_text())
 D=[]
 for g in P:
    V=read(g['file'])[1]
    T=[];C=co.Counter();jobs={};W=co.Counter()
    for Z in g['cases']:
       z=prove(V,Z['I']+Z['H'],jobs)
       R=len(Z['H']);C[R,z is not None]+=1
       if z is None:T.append(Z)
       else:W[next(iter(z),'last')]+=1
    print(g['file'],dict(C),dict(W),'unsolved',len(T),'terminal Koszul calls',len(jobs),flush=True)
    D.append(dict(file=g['file'],counts=[[x,y,z]for (x,y),z in sorted(C.items())],proofs=dict(W),open=T))
 with Path('FMM-A1708-joint-small-packet-rank-bounds-result.json').open('x')as file:json.dump(D,file,indent=2)
if __name__=='__main__':main()
