"""Three-set Venn lower bound on coordinate overlaps for the near-full integer frontier."""
from integer_frontier import *
from itertools import combinations,product
from functools import lru_cache
@lru_cache(None)
def venn(d,a,b,c):
 sol=[]
 for x in range(max(a+b-d,0),min(a,b)+1):
  for y in range(max(a+c-d,0),min(a,c)+1):
   for z in range(max(b+c-d,0),min(b,c)+1):
    lo=max(0,x+y-a,x+z-b,y+z-c);hi=min(x,y,z,d-a-b-c+x+y+z)
    if lo<=hi:sol.append((x,y,z,hi)) # only larger triple intersection helps
 return sol
@lru_cache(None)
def trip_loss(P):
 choices=[venn(t[j],*(p[j] for p in P)) for j in range(3)]
 return min(sum(u[k]*v[k]*w[k] for k in range(3))-u[3]*v[3]*w[3] for u,v,w in product(*choices))
if __name__=='__main__':
 cat=json.loads((h.parent/'astra-six-composition/catalogues/perminov.json').read_text());R.T={q:313 if q==t else prod(q) if min(q)==1 else cat['x'.join(map(str,q))]['ranks']['Z'] for q in R.T};
 A=M.subsets(t,319,434);F=sorted((x,k) for k in A if (x:=M.mixedcap(t,k)[0])>=434);fin=[]
 for x,k in F:
  U=sum(map(prod,k))-max(trip_loss(tuple(sorted(s))) for s in combinations(k,3));
  if U>=434:fin.append((U,k))
 print('initial, post-mixed, not ruled out:',len(A),len(F),len(fin),flush=True);print(fin)
