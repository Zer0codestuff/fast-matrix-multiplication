"""Recover early E45 exact adaptive recipes for two narrow closure footprints requested by B."""
from pathlib import Path
from itertools import product
import subprocess,sys,json,time
from E45_adaptive_outer_scan import outer
p=Path(__file__).parent
K=[(a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)];O,M=outer();H=[];n=46;targets={(28,42,44):25143,(42,44,44):34103};
for m in ('base','adaptive'):
  W=dict(zip(K,map(int,(p/f'E48-rank-table-expanded_astra-{m}-cap96.txt').read_text().split()),strict=True));A={k:v for k,v in W.items()if k[-1]<=n};
  print('input',m,[A[z]for z in targets],flush=True)
  z0=[f'{n} {len(O)}',' '.join(str(x)for x in A.values())]
  for Q,L,i,pi in O:
    z0.append(' '.join(map(str,(*Q,len(L),i))));z0.extend(' '.join(str(t)for h in a for t in h)for a in L)
  J=json.loads(subprocess.check_output([p/'E45_adaptive_outer.run'],input='\n'.join(z0)+'\n',text=True));
  for a,b,c,b0,r,j,x,y,z,*K0 in J:
    g=tuple(sorted((a,b,c)));T=[q for q,w in targets.items()if all(x<=y for x,y in zip(q,g))and r<=w]
    if not T:continue
    Q,L,i,pi=O[j];d=(a,b,c);wide=(x,y,z);subs=[]
    for i0,cnt in enumerate(K0):
      if not cnt:continue
      u=tuple(d[i]//Q[i]+int(bool(i0>>i&1))for i in range(3));subs.append((u,cnt,A[tuple(sorted(u))]))
    assert sum(x*y for _,x,y in subs)==r
    h=dict(shape=d,prior=b0,rank=r,source=M[i],outer=Q,perm=pi,wide=wide,leaves=subs,targets=T);H.append(h);print(h,flush=True)
(p/'F53-B-LEAF-PROVENANCE.json').write_text(json.dumps(H,indent=2)+'\n')
