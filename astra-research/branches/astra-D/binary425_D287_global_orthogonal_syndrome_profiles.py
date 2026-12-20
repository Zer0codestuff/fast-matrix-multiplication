"""Exact integer census implied by the three-plane and orthogonal-span bounds."""
import gzip,json
def enumerate_profile(d):
 R={}
 for w in range(33):
  z=d-2*w
  if z<0:continue
  for x in range(max(0,56-2*d),25):
   y=32-x-z-w
   if y<0:continue
   for D in range((x+1)//2,13):
    for l in range(max(0,x-D),D+1):
     for q in range(13-D):
      N=20-l+q
      r=32-x-N
      if r<0:continue
      for k in range(min(q,y)+1):
       ht=q//2 if q!=1 else 0
       hk=k//2 if k!=1 else 0
       if 20-l>w+q-k+ht:continue
       if min(y,k+hk)+z+w<N:continue
       R.setdefault((x,y,z,w),[]).append((D,l,q,k))
 return R
out={d:enumerate_profile(d)for d in range(16,65)}
print('d : minimum number of high products')
for d,Q in out.items():print(d,min(p[-1] for p in Q) if Q else None,len(Q))
assert all(min(p[-1]for p in out[d])==w for d,w in [(19,7),(20,7),(21,7),(22,6),(23,6),(24,6),(25,5),(26,5),(27,5),(28,4),(29,4),(30,4)])
with gzip.open('binary425-D287-global-orthogonal-syndrome-profiles.json.gz','wt')as f:
 json.dump({d:[(p,a)for p,a in sorted(Q.items())]for d,Q in out.items()},f,separators=(',',':'))
