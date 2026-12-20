"""A minimal-exterior binary MM basis has a rank-one-free internal correction space."""
from pathlib import Path
import collections,itertools,json
D=json.load(open('binary425-D115-one-extra-coset-results.json'))['pool']
def maximum(rows,F):
 C=[z for _,_,z in rows]; n=len(C);best=1
 def dfs(j,span,B,anchor):
  nonlocal best
  best=max(best,len(B))
  if len(B)+n-j<=best:return
  for k in range(j,n):
   z=C[k]^C[anchor]
   if z in span:continue
   X={z^x for x in span}
   if X&F:continue
   dfs(k+1,span|X,B+[k],anchor)
 for i in range(n):dfs(i+1,{0},[i],i)
 return best
for i,r in enumerate(D):
 F=set(r['inside_coords']);C={int(x['pivot'][0],16):maximum(x['rows'],F)for x in r['productive_cosets']};H=collections.Counter(C.values());E=[];hi=0
 for (a,x),(b,y) in itertools.combinations(C.items(),2):
  z=C.get(a^b,1); q=x+y+z
  if q>hi:hi=q;E=[]
  if q==hi:E.append((a,b,a^b,x,y,z))
 print(i,H,'max pair',sum(sorted(C.values(),reverse=True)[:2]),'triple cap',hi,'top',len(E),'max singleton pair',max(H)+2)
 Path(f'binary425-D406-quota2-stock-max-seed{i}.json').write_text(json.dumps({'safe_affine_histogram':H,'triple_cap':hi,'maximizing_pairs':E,'capacities':{str(k):v for k,v in C.items()}},indent=2)+'\n')
