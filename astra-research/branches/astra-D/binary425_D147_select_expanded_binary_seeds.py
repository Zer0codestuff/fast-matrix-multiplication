from pathlib import Path
import collections,itertools,json,random
from binary425_D142_oblique_neutral_pool import nearflags,convert,profiles
from binary425_D109_single_axis_tangent import D,calc,target
from binary425_D144_grouped_dyad_transfers_newlabel import scan
def native(path):
 L=path.read_text().splitlines();i=0
 while i<len(L):
    s=L[i].split();i+=1
    if not s or s[0]!='NEUTRAL':continue
    _,state,chart,axis,partial,r,*_=s;r=int(r);assert r==33
    T=[tuple(map(int,z.split()))for z in L[i:i+r]];i+=r
    assert calc(T)==target and all(all(x)for x in T)
    yield {'terms':T,'source':path.name,'source_id':98,'chart':[int(chart),int(axis)]}

Q=json.loads(Path('binary425-D142-exact-oblique-rank33-pool.json').read_bytes())['pool']
two=[]
A=json.loads(Path('binary425-D143-two-axis-catalog-verified.json').read_bytes())['sources']
P=Path('binary425-D143-two-axis-restriction.log')
F=P.read_text().splitlines();j=0;seen=set()
while j<len(F):
    x=F[j].split();j+=1
    if not x or x[0]not in ('NEUTRAL','SUCCESS'):continue
    _,source,a,b,raw,r=x;source,a,b,raw,r=map(int,(source,a,b,raw,r))
    t=convert([tuple(map(int,z.split()))for z in F[j:j+r]]);j+=r
    assert len(t)==r and calc(t)==target and all(all(z)for z in t)
    key=(a,b,profiles(t))
    if key in seen:continue
    seen.add(key)
    two.append({'terms':t,'source':A[source]['source'],'source_id':100+source,'chart':[a,b],'rank':r})
    if r<=32:
      Path('binary425-D147-BINARY-RANK32-PROJECTION.json').write_text(json.dumps(two[-1],indent=2)+'\n')
      raise SystemExit
Q.extend(two)
Q+=list(native(Path('binary425-D138-neutral-lift-seed1.log')))
S={}
for r in Q:
    T=[tuple(t)for t in r['terms']]
    F=[collections.Counter(t[a]for t in T)for a in range(3)]
    p=tuple(sum(v*(v-1)//2 for v in m.values())for m in F)
    alt=profiles(T)
    m=r['source_id'];key=(m,tuple(r['chart']))
    r['flip_pairs']=p
    a=S.setdefault(key,[])
    a.append((sum(p),alt,r))
R=[];used=set()
for k,G in S.items():
    G.sort(key=lambda t:(-t[0],t[1]))
    for _,_,x in G[:2]:
      k0=tuple(sorted(map(tuple,x['terms'])))
      if k0 not in used:used.add(k0);R.append(x)
per={}
for r in R:per.setdefault(r['source_id'],[]).append(r)
Sel=[]
for k,v in sorted(per.items(),key=lambda z:(z[0] not in(98,103,9,10,24,35,36,37),z[0])):
    v.sort(key=lambda r:-sum(r['flip_pairs']))
    Sel.extend(v[:4])
# A wider passive chart slate and a bounded small active slate use the same exact text format.
for file,Q in [('binary425-D147-expanded-selected-seeds',Sel),('binary425-D147-expanded-diverse-charts',R)]:
 Path(file+'.json').write_text(json.dumps({'shape':[4,2,5],'pool':Q},separators=(',',':'))+'\n')
 with open(file+'.txt','w')as f:
    print(len(Q),file=f)
    for r in Q:
     assert calc(r['terms'])==target
     print('4 2 5 33',file=f)
     for a in range(3):
      for t in r['terms']:print(*((t[a]>>i)&1 for i in range(D[a])),file=f)
print('oblique two-axis diversified',len(two),'broader chart pool',len(R),'active slate',len(Sel),flush=True)
for j,r in enumerate(Sel):
    T=list(map(tuple,r['terms']))
    Z,h=scan(T)
    if Z:
       Path('binary425-D147-BINARY-RANK32-GROUP-TRANSFER.json').write_text(json.dumps({'shape':[4,2,5],'rank':len(Z),'terms':Z,'source':r,'transfer':h},indent=2)+'\n')
       print('EXACT RANK',len(Z),'seed',j,h,flush=True)
       break
else: print('none of selected seeds directly reduces by the strengthened grouped transfer',flush=True)
