"""Independent exact termwise replay of materialized adaptive Strassen-like outer witnesses."""
from pathlib import Path
from collections import defaultdict
from itertools import product, permutations
from fractions import Fraction
from math import gcd
import gzip,json,hashlib,sys

E=Path('../astra-E')
# Read as ordered, noncommutative products. Each triple is sparse (row,col) -> ±1.
# This is the source 2x2x2 stencil in declared m1..m7 order.
A=[{(1,0):1},{(1,0):1,(1,1):1},{(0,1):1,(1,0):1},{(0,1):1},{(0,0):1,(0,1):1},{(0,0):1,(1,0):-1},{(0,1):1,(1,1):-1}]
B=[{(0,0):1,(1,0):-1},{(1,0):1},{(0,1):1,(1,0):1},{(0,1):1,(1,1):-1},{(0,1):1},{(0,0):1,(0,1):1},{(1,0):1,(1,1):1}]
D=[{(0,0):1,(0,1):1},{(0,1):1,(1,1):-1},{(0,0):1,(1,1):1},{(1,0):-1,(1,1):-1},{(0,0):-1,(1,0):1},{(0,0):1},{(1,1):-1}] # output trace layout (c-j,c-i)
def base():
 O=list(zip(A,B,D,strict=True));V=defaultdict(int)
 for u,v,w in O:
    for x,y,z in product(u,v,w):V[x,y,z]+=u[x]*v[y]*w[z]
 assert {t:c for t,c in V.items() if c}=={((i,j),(j,k),(k,i)):1 for i,j,k in product(range(2),repeat=3)}
 return O
def rec(line):
 G=iter(map(int,line.split()));w=Fraction(next(G),next(G));X=[]
 for i in range(3):
    q=next(G);X.append([(next(G),next(G))for _ in range(q)])
 assert next(G,None) is None
 return w,X
def header(line):
 s,*v=line.split();assert s==b'FMMQ1';a,b,c,n=map(int,v);return (a,b,c),n
def norm(E0):
 if not E0:return 0,()
 K=sorted(E0);d=gcd(*(a for i,a in K));d=d if K[0][1]>0 else -d
 return d,tuple((i,v//d)for i,v in K)
def ref(K,X):
 out=[]
 for p0,t in enumerate(K):
    u=K[(p0+1)%3]
    M=[]
    for z in range(t*u):
       j,k=divmod(z,u)
       M.append([(i,j0,a)for (i,j0),a in X[p0].items()])
    out.append(M)
 return out
def run(path,out):
 J=json.loads(Path(str(path).removesuffix('.txt.gz')+'-certificate.json').read_text())
 outer=base();P=J['partitions'];target=tuple(map(sum,P));assert target==tuple(J['shape'])
 offs=[(0,v[0])for v in P];hash0=hashlib.sha256();N=0;rows=[]
 with gzip.open(path,'rb')as F0:
  line=F0.readline();hash0.update(line);shape,n=header(line);assert shape==target and n==J['rank']
  for s,cell in enumerate(outer):
   K=tuple(min(max(P[h][i]for i,j in cell[h]),max(P[h][j]for i,j in cell[(h-1)%3]))for h in range(3))
   ob=J['leaves'][s];assert ob['term']==s and tuple(ob['effective_shape'])==K
   M=[]
   for h in range(3):
      k=(h+1)%3;m=[]
      for i,j in product(range(K[h]),range(K[k])):
         m.append([( (offs[h][r]+i)*target[k]+offs[k][c]+j,sg) for (r,c),sg in cell[h].items() if i<P[h][r]and j<P[k][c]])
      M.append(m)
   check=hashlib.sha256()
   with gzip.open(E/ob['source'],'rb')as G:
    line=G.readline();check.update(line);L,r=header(line);assert r==ob['leaf_rank']
    pi=next(p for p in permutations(range(3))if tuple(L[h]for h in p)==K)
    assert r==ob['active'] # these two witnesses retain every factor
    for s1,leaf in enumerate(G):
       check.update(leaf);w,U=rec(leaf);I=[]
       for h in range(3):
          a=pi[h];b=pi[(h+1)%3]
          if (a+1)%3==b:Y=U[a]
          else:Y=[((q%L[a])*L[b]+q//L[a],v)for q,v in U[b]]
          d,P0=norm([(outidx,c*sg)for j,c in Y for outidx,sg in M[h][j]])
          assert d;w*=d;I.append(P0)
       ref0=F0.readline();assert ref0;hash0.update(ref0);c,R=rec(ref0)
       for h,V0 in enumerate(R):
          d,Y=norm(V0);c*=d
          assert I[h]==Y,(s,s1,h,len(I[h]),len(Y))
       assert c==w,(s,s1,c,w)
       N+=1
    assert s1+1==r
   rows.append(dict(term=s,effective_shape=K,source=ob['source'],source_sha256_uncompressed=check.hexdigest(),active=r))
   print(s,K,N,check.hexdigest(),flush=True)
  assert not F0.read()
 sha=hash0.hexdigest();assert N==n and sha==J['sha256_uncompressed']
 O=dict(shape=target,all_factor_terms_replayed=N,outer_tensor_entries=64,sha256_uncompressed=sha,leaves=rows)
 out.write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k!='leaves'},flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]))
