"""Exact binary 667/183 hyperplane projection and two-axis paired
recompression; retain binary and integer claims separately."""
from pathlib import Path
import collections as co,itertools as it,json
from fmm_a1984_KauersWood_667_restriction import data

def bits(x):return sum((z%2)<<i for i,z in enumerate(x))
def support(v):
 while v:
  i=v.bit_length()-1;yield i;v^=1<<i
def par(v):return v.bit_count()%2
def inv(L,n):
 A=[r|(1<<(i+n))for i,r in enumerate(L)];N=(1<<n)-1
 for j in range(n):
  k=next(i for i in range(j,n)if(A[i]>>j)&1)
  A[j],A[k]=A[k],A[j]
  for i in range(n):
   if i!=j and (A[i]>>j)&1:A[i]^=A[j]
 assert [z&N for z in A]==[1<<i for i in range(n)]
 return [v>>n for v in A]
def form(F,u,v):
 j=next(support(v))
 E=[(1<<l)|(((v>>l)&1)<<j)for l in range(7)if l!=j]
 N=[sum(((col>>r)&1)<<i for i,col in enumerate([*E,u]))for r in range(7)];L=inv(N,7)[:6]
 assert all(not par(l&u)for l in L)and all(not par(v&e)for e in E)
 R=[]
 for A,B,C in F:
  b=sum(par(r&t)<<(6*i+j)for i,r in enumerate(B)for j,t in enumerate(L))
  c=sum(par(r&t)<<(6*i+j)for i,r in enumerate(C)for j,t in enumerate(E))
  if A and b and c:R.append([A,b,c])
 return R
def compact(F,h):
 a,b=(h+1)%3,(h+2)%3
 R={};V=[]
 def dyad(x,y):return sum(y<<(36*i)for i in support(x))
 for z in F:
  d=dyad(z[a],z[b]);w=0
  while d:
   j=d.bit_length()-1
   if j not in R:
    R[j]=d,w^(1<<len(V));V.append(z.copy());break
   p,q=R[j];d^=p;w^=q
  else:
   for j in support(w):V[j][h]^=z[h]
 return [z for z in V if all(z)]
def verify(F):
 T=[[0]*36 for _ in range(36)]
 for a,b,c in F:
  for i,j in it.product(support(a),support(b)):T[i][j]^=c
 assert all(T[a][b]==((1<<(a//6*6+b%6)) if a%6==b//6 else 0)for a in range(36)for b in range(36))
def main():
 P='FMM-A1984-Lille-KauersWood-667-183-LRP.bz2'
 F,orientation,digest=data(P,(6,6,7))
 D=[[bits(a),[bits(b[i:i+7])for i in range(0,42,7)],[bits(c[i:i+7])for i in range(0,42,7)]]for a,b,c in F]
 B=co.defaultdict(int);C=co.defaultdict(int);base=0
 for i,(a,b,c) in enumerate(D):
  sb=set(b)-{0};sc=set(c)-{0}
  if not(a and sb and sc):base|=1<<i
  if len(sb)==1:B[next(iter(sb))]|=1<<i
  if len(sc)==1:C[next(iter(sc))]|=1<<i
 R=sorted([(len(D)-(base|B[u]|C[v]).bit_count(),u,v)for u,v in it.product(range(1,128),repeat=2)if par(u&v)])
 print('raw minimum',R[0],flush=True);best=999;out=[]
 for n,u,v in R[:200]:
  T=form(D,u,v);assert len(T)==n
  W=[compact(T,h)for h in range(3)]
  G=min(W,key=len)
  while len(G)<len(T):
   T=G;G=min([compact(T,h)for h in range(3)],key=len)
  m=len(G)
  if m<best:
   best=m;verify(G);W0=dict(u=u,v=v,raw=n,rank=m,formula=G,exact=True)
   print('best',m,'raw',n,'lines',u,v,flush=True)
  out.append([n,m,u,v])
  if m<=151:break
 with Path('FMM-A1987-667-to-666-exact-binary-hyperplane-result.json').open('x')as file:
  json.dump(dict(num_all=len(R),raw_min=R[0][0],minimizers=[(u,v)for n,u,v in R if n==R[0][0]],tried=out,best=W0),file,indent=2)
if __name__=='__main__':main()
