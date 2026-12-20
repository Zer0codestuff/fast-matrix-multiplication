from pathlib import Path
from collections import Counter
import json
def trans(x,a,b):
 return sum(((x>>(i*b+j))&1)<<(j*a+i)for i in range(a)for j in range(b))
def A2(a):
 u=sum(((a>>(2*i))&1)<<i for i in range(4));v=sum(((a>>(2*i+1))&1)<<i for i in range(4))
 return bool(u and v and u!=v)
def B2(a):
 u=a&31;v=a>>5
 return bool(u and v and u!=v)
def run(T):
 a=sum(A2(u)for u,v,w in T);b=sum(B2(v)for u,v,w in T)
 d=sum(A2(u)and B2(v)for u,v,w in T)
 x=sum(not(A2(u)or B2(v)) and ((u&0x55!=0 and v&31!=0)^(u&0xaa!=0 and v>>5!=0)) for u,v,w in T)
 return a,b,d,x
Q=Counter();E={};save=0
with Path('binary425-D151-one-plus-two-restriction-final.log').open()as f:
 for l in f:
  if not l.startswith('NEUTRAL '):continue
  S=[tuple(map(int,next(f).split()))for _ in range(33)]
  T=[(trans(a,2,4),trans(c,5,2),trans(b,4,5))for a,b,c in S]
  a,b,d,x=run(T);Q[a,b,d,x]+=1
  if (a+b,d,x) not in E:E[a+b,d,x]=dict(terms=T,profile=(a,b,d,x))
D=dict(histogram=sorted((a,b,d,x,q)for (a,b,d,x),q in Q.items()),minima=sorted((v for (k,*_),v in E.items()),key=lambda z:sum(z['profile'][:2]))[:70])
print('all',sum(Q.values()),'hist combined',dict(sorted(Counter({k:sum(v for (a,b,d,x),v in Q.items()if a+b==k)for k in {a+b for a,b,d,x in Q}}).items())),flush=True)
for k in sorted(E)[:15]:print(k,E[k]['profile'])
Path('binary425-D267-inner-rank-seed-census.json').write_text(json.dumps(D,indent=2)+'\n')
