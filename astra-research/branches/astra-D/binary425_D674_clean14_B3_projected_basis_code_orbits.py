from itertools import combinations_with_replacement,permutations
from collections import Counter
import json
def span(seq):
 S={0}
 for x in seq:S.update({u^x for u in S})
 return S
def gen():
 for a,b,c in permutations(range(1,8),3):
  if len(span((a,b,c)))!=8:continue
  M=[0,a,b,a^b,c,a^c,b^c,a^b^c]
  for w in range(8):yield M+[8|(q^w) for q in M]
G=list(gen());assert len(G)==1344
def im(a,g):return tuple(sorted(g[x]for x in a))
rows=[]
for m in (4,5):
 U=set(combinations_with_replacement(range(8,16),4))
 J={(a,0)for a in U} if m==4 else {(a,b)for a in U for b in range(8,16)}
 def pair(x,g):
  p,b=x
  return im(p,g),g[b]
 H=[]
 while J:
  q=min(J);F={pair(q,g)for g in G};J-=F
  H.append((q,[g for g in G if pair(q,g)==q],len(F)))
 print('active marked',m,len(H))
 for (a,x),St,O in H:
  C=set(combinations_with_replacement(range(1,8),11-m));q0=0
  while C:
   u=min(C);V={im(u,g)for g in St};C-=V
   W=a+tuple(sorted(((x,)if x else ())+u))
   weights=[sum((f&v).bit_count()%2 for v in W)for f in range(1,16)]
   if min(weights)<m:continue
   assert min(weights)==m
   if any(Counter(W).get(x,0)>4 for x in range(1,16)):continue
   rows.append(dict(first=a,tail=W[4:],weight=m,orbit=O*len(V)))
   q0+=1
  if q0:print('chart',m,a,x,'patterns',q0)
print('TOTAL',len(rows),Counter(p['weight']for p in rows))
open('binary425-D674-clean14-B3-projected-codes.txt','w').write(''.join(' '.join(map(str,(*z['first'],*z['tail'])))+'\n'for z in rows))
open('binary425-D674-clean14-B3-projected-codes.json','w').write(json.dumps(rows, separators=(',',':'))+'\n')
