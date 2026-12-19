"""Re-solve overlapping W-line packets after verified nonlinear exact F2 transfers."""
from pathlib import Path
from itertools import product,combinations,chain
from argparse import ArgumentParser
from collections import defaultdict,Counter
import json,random
import binary312_A255_fixedW_small_nonlinear_fibers as F
from binary312_trade_census import load_all,exact,target
from binary312_patch_relations import reduce
F.chain=chain

def run(opt):
 base=load_all()[0];assert exact(base)==target;B=tuple(sorted(base))
 src=json.loads(opt.source.read_text())['genuine'];T=[];R=random.Random(606584)
 group=defaultdict(list)
 for i,t in enumerate(base):group[t[2]].append(i)
 W=sorted(group)
 P=set()
 for a,b in combinations(W,2):
    if (c:=a^b)<=b or c not in group:continue
    line=(a,b,c);I=set(line)|{0}
    pools=defaultdict(list)
    for w in W:
      if w not in I:pools[min(w^v for v in I)].extend(group[w])
    for U in product(*(group[w] for w in line)):
       H=[i for w in line for i in group[w] if i not in U]
       for j in H:P.add(tuple(sorted((*U,j))))
       for J in combinations(H,2):P.add(tuple(sorted(U+J)))
       for pool in pools.values():
          for j,k in product(pool,H):P.add(tuple(sorted((*U,j,k))))
          for J in combinations(pool,2):P.add(tuple(sorted(U+J)))
 P=sorted(I for I in P if min(I)<275<=max(I))
 assigned={t:i for i,t in enumerate(base)};assert len(assigned)==313
 seen={B}
 for record in src:
    A=tuple(map(tuple,record['scheme']));assert exact(A)==target
    want=set(A);D=defaultdict(list);old=list(base);missing=[]
    for i,t in enumerate(base):
       if t not in want:missing.append(i);D[t[2]].append(i)
    for t in sorted(want-set(base)):
       old[D[t[2]].pop()]=t
    assert tuple(sorted(old))==A and all(x[2]==y[2]for x,y in zip(old,base))
    assert set(missing)<=set(record['slots'])
    NG=[]
    for h in range(3):
       c=Counter(t[h]for t in old);NG.append(sum(v*(v-1)//2 for v in c.values()))
    T.append((sum(NG)+R.random()*5,len(missing),old,tuple(missing),tuple(record['slots'])));seen.add(A)
 T.sort(key=lambda t:(-t[0],-t[1],t[-1]))
 ranked=[];S=set()
 for p in T:
    k=p[-1]
    if k in S:continue
    S.add(k);ranked.append(p)
 print('frontier seeds',len(ranked),'total seeds',len(T),'packets',len(P),flush=True)
 O=[];stats=[]
 for a,(score,z,A,changed,I0) in enumerate(ranked[:opt.seeds]):
    old=set(changed)
    candidates=[I for I in P if old&set(I) and not old<=set(I)]
    # exact solving priority: intersect twice, then spans with small projected matrices;
    # if packet is capped for this scouting pass, it is not called a barrier.
    candidates.sort(key=lambda I:(-len(old&set(I)),R.random()))
    total=0;novel=0
    for I in candidates[:opt.packets]:
       Q=F.local(A,list(I),opt)
       total+=1
       for x in Q['samples']:
          M=dict(x['updated'])
          Z=[tuple(M[i]) if i in M else t for i,t in enumerate(A) if i not in I or i in M]
          Z=tuple(sorted(reduce(Z)))
          if Z in seen:continue
          seen.add(Z);assert exact(Z)==target
          O.append(dict(slotset=I,base_frontier=I0,base_changed=changed,scheme=Z));novel+=1
          if len(Z)<313:
             print('WIN',len(Z),I,I0,flush=True)
             opt.output.with_name(opt.output.stem+'_WIN.json').write_text(json.dumps(Z));raise SystemExit(0)
    stats.append(dict(base=I0,candidates=len(candidates),visited=total,new=novel))
    print(a,I0,changed,'solved',total,'new',novel,'total',len(O),flush=True)
    opt.output.write_text(json.dumps(dict(genuine=O,stats=stats),separators=(',',':'))+'\n')
if __name__=='__main__':
 P=ArgumentParser();P.add_argument('source',type=Path);P.add_argument('output',type=Path);P.add_argument('--seeds',type=int,default=10);P.add_argument('--packets',type=int,default=100);P.add_argument('--seconds',type=int,default=3);P.add_argument('--cap',type=int,default=800000);P.add_argument('--maxdim',type=int,default=5);P.add_argument('--save',type=int,default=500)
 run(P.parse_args())
