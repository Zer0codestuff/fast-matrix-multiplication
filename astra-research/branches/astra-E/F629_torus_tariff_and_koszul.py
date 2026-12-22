#!/usr/bin/env python3
from pathlib import Path
from itertools import product,combinations,permutations
from functools import lru_cache
from collections import Counter
import json
from F616_fractional_projection_cut_saturated import coords,marker,Wt
P=Path(__file__).parent
def rank(A,p=65521):
 if not A:return 0
 A=[[x%p for x in a] for a in A]
 r=0
 for j in range(len(A[0])):
  i=next((k for k in range(r,len(A)) if A[k][j]),None)
  if i is None:continue
  A[i],A[r]=A[r],A[i]
  d=pow(A[r][j],-1,p)
  for k in range(r+1,len(A)):
   if A[k][j]:
     q=(A[k][j]*d)%p;A[k]=[(a-q*b)%p for a,b in zip(A[k],A[r])]
  r+=1
  if r==len(A):return r
 return r
@lru_cache(None)
def brank(S):
 if not S:return (0,[])
 if len(S)==8:return (7,['M2 border rank'])
 val=max(len({a[g] for a in S}) for g in range(3));why=['flattening',val]
 for g,h,j in permutations(range(3)):
  U=sorted({a[g] for a in S});V=sorted({a[h] for a in S});W=sorted({a[j] for a in S})
  for p in range(1,len(U)-1):
   A0=list(product(combinations(U,p),V));A1=list(product(combinations(U,p+1),W))
   O={a:i for i,a in enumerate(A1)};B=[[0]*len(A0) for _ in A1]
   for i,(f,v) in enumerate(A0):
    for a in S:
      if v!=a[h] or a[g] in f:continue
      t=tuple(sorted((a[g],*f)));z=sum(w<a[g] for w in f)
      B[O[t,a[j]]][i]+=(-1)**z
   r=rank(B);d=len(list(combinations(U[1:],p)));C=(r+d-1)//d
   if C>val:val=C;why=['Koszul',g,h,j,p,r,d]
 return val,why
def add(x,y):return(x[0]+y[0],x[1]+y[1])
def scale(x,t):return(x[0]*t,x[1]*t)
def sub(x,y):return(x[0]-y[0],x[1]-y[1])
def nn(x):
    a,b=x
    if a>=0 and b>=0:return True
    if a<0 and b<=0:return False
    return a*a>=11*b*b if a>=0 else a*a<=11*b*b
if __name__=="__main__":
 source=json.loads((P/'F628_EXACT_NO_LOOKAHEAD_ARBITRARY_HISTOGRAMS.json').read_text())
 out=[];cnt=0
 for v in source:
   if not v['strict']:continue
   s=(v['s']>>8,v['s']>>4&15,v['s']&15);flags=v['flags']
   cut={}
   for t in flags:
      new=tuple(m&~((t>>(2-g)&1)<<x) for g,(m,x) in enumerate(zip(s,marker)))
      S=tuple(k for k in coords if all(m>>j&1 for m,j in zip(new,k)))
      cut[t]=brank(S)
   rem=[]
   for a in v['strict']:
      if all(sum(n for f,n in zip(flags,a) if not f&t and f.bit_count()<=1)>=r for t,(r,proof) in cut.items()):rem.append(a)
   cnt+=not rem
   out.append([v['s'],cut,rem])
 (P/'F629_EXACT_TORUS_PRICE_CUT.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
 print('additional closures by torus border cut',cnt,'of',len(out),'remaining',len(out)-cnt)
 print('atlas',Counter((len(S),brank(S)[0]) for S in set(tuple(k for k in coords if all(m>>j&1 for m,j in zip(s,k))) for s in Wt)))
