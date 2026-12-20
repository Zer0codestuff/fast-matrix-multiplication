"""Exact canonical integer bounds combining D287 rank counts with cleaned-strip >=13."""
import gzip,json
from pathlib import Path
src=json.load(gzip.open('binary425-D287-global-orthogonal-syndrome-profiles.json.gz','rt'))
results={}
for key,old in src.items():
 d=int(key)
 baseline={tuple(t):[p for p in P if p[0]+p[1]==t[0]]for t,P in old}
 baseline={t:P for t,P in baseline.items()if P}
 new={}
 for (x,y,z,w),P in baseline.items():
  F=[]
  for D,ell,q,k in P:
   N=20-ell+q
   for m in range(k,min(q,k+z)+1):
    for ro in range(min(y-k,k//2)+1):
     # Bad projected span has dimension m+rb. Orthogonal span has dimension k+ro,
     # and adding the z mixed spans raises total dimension by at most z.
     rbmin=max(0,N-w-m,ro)
     rbmax=min(m-k+m//2,k+ro+z-m,y+z-m)
     if rbmin>rbmax:continue
     # Orthogonal wrongs have at most k-ro independent physical directions because
     # the common physical ro-plane appears in all three missing-coordinate groups.
     emax=k-ro+2*(m-k)+3*(q-m)-(rbmin>m-k+ro)
     if ell+emax<13:continue
     F.append((D,ell,q,k,m,ro,rbmin,rbmax,emax))
  if F:new[(x,y,z,w)]=F
 results[d]=new
 if d<=30:
  print('d',d,'canonical old/new',len(baseline),len(new),'dimension cases old/new',sum(map(len,baseline.values())),sum(map(len,new.values())))
  if d in (19,20,21,22):
   for t,F in sorted(new.items()):print(t,F)
with gzip.open('binary425-D525-canonical-triangle-savings-census.json.gz','wt')as f:
 json.dump({d:list(T.items())for d,T in results.items()},f,separators=(',',':'))
