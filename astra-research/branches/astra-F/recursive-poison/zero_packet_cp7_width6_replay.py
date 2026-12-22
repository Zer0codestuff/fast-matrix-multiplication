#!/usr/bin/env python3
"""Independent ordered tensor verifier for the two newly minimized packets."""
import json,itertools
from pathlib import Path
P=Path(__file__).parent
bf=lambda n,d:[(n>>i)&1 for i in range(d)]
res={}
for f in sorted(P.glob('zero_packet_cp7_width6_relation*.json')):
 D=json.loads(f.read_text());B,C,T=D['B'],D['C'],D['terms']
 shape=(7,len(B),len(C))
 def digits(s):return [bf(v,d) for v,d in zip(s,shape)]
 def mon(J):return [a*b*c for a,b,c in itertools.product(*J)]
 def columns(B):return [sum(((a>>j)&1)<<i for i,a in enumerate(B)) for j in range(7)]
 dual=[0]*(shape[0]*shape[1]*shape[2])
 for j,(b,c) in enumerate(zip(columns(B),columns(C))):
  dual=[x+y for x,y in zip(dual,mon(digits((1<<j,b,c))))]
 tape=[digits(t) for t in T]
 cnt=[sum(x) for x in zip(*(mon(t) for t in tape))]
 assert len(tape)==28 and all(x%2==0 for x in cnt)
 scalar=sum(v*x//2 for v,x in zip(dual,cnt));assert scalar%2
 for t in tape:
  for i,d in enumerate(shape):
   for j in range(d):
    u=t[:];u[i]=bf(1<<j,d)
    assert sum(a*b for a,b in zip(dual,mon(u)))%2==0
 BC=[tuple(a*b for a,b in itertools.product(bf(x,shape[1]),bf(y,shape[2]))) for x,y in zip(columns(B),columns(C))]
 def mask(x):return sum(u<<i for i,u in enumerate(x))
 S={0}
 for x in BC:
  q=mask(x);assert q not in S
  S.update({w^q for w in S})
 rank_one=set()
 for x,y in itertools.product(range(1,1<<shape[1]),range(1,1<<shape[2])):
  q=mask(tuple(a*b for a,b in itertools.product(bf(x,shape[1]),bf(y,shape[2]))))
  if q in S:rank_one.add(q)
 assert rank_one==set(map(mask,BC)) and len(rank_one)==7
 res[f.stem]=dict(shape=shape,products=len(T),terms_verified=len(cnt),derivatives=len(T)*sum(shape),odd_carry_pairing=scalar,rank_one_lines=len(rank_one))
print(json.dumps(res,sort_keys=True))
(P/'zero_packet_cp7_width6_replay_result.json').write_text(json.dumps(res,indent=2)+'\n')
