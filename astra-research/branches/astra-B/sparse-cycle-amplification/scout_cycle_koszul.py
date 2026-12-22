from itertools import combinations,product
from random import Random
from flint import nmod_mat
p=65521
for n in (3,4,5,6,7,8):
 P=[(i,j)for i in range(n)for j in (i,(i+1)%n)]
 T=[(2*i+q,2*j+q,b)for b,(i,j)in enumerate(P)for q in range(2)]
 o=[]
 for axis in (0,1,2):
  for q in (3,5,7):
   if q>2*n:continue
   a=(q-1)//2;b=a+1
   U=list(combinations(range(q),a));V=list(combinations(range(q),b));J={v:i for i,v in enumerate(V)}
   X=Random(9678+axis+q)
   L=[[X.randrange(-5,6)for i in range(2*n)]for j in range(q)]
   M=[[0]*(len(U)*2*n)for _ in range(len(V)*2*n)]
   for t in T:
    i,j,k=t[axis:]+t[:axis]
    for b0,v in enumerate(U):
     for r in range(q):
      if r in v:continue
      u=tuple(sorted((r,*v)));M[J[u]*2*n+k][b0*2*n+j]+=(-1)**u.index(r)*L[r][i]
   d=nmod_mat(M,p).rank()
   r=__import__('math').comb(q-1,a);o.append([axis,q,d,r,(d+r-1)//r])
 print(n,o,flush=True)
