from itertools import combinations_with_replacement
from collections import Counter
import json
import sys
k=int(sys.argv[1])
def rank3(x):
 S={0}
 for v in x:S.update({a^v for a in S})
 return len(S)==8
def gen():
 for a in range(1,8):
  for b in range(1,8):
   for c in range(1,8):
    if not rank3((a,b,c)):continue
    M=[0,a,b,a^b,c,a^c,b^c,a^b^c]
    for w in range(8):yield M+[8|(q^w) for q in M]
G=list(gen());assert len(G)==1344
A=set(combinations_with_replacement(range(8,16),4))
def im(a,g):return tuple(sorted(g[x]for x in a))
R=[]
while A:
 a=min(A)
 O={im(a,g)for g in G};A-=O
 H=[g for g in G if im(a,g)==a]
 R.append((a,H,len(O)))
print('active orbit sizes',[(a,len(H),m)for a,H,m in R])
rows=[];count=0
for a,H,O in R:
 if max(Counter(a).values())>3:continue
 Q=set(combinations_with_replacement(range(1,8),9-k));n=0; raw=0; cases=Counter()
 while Q:
  q=min(Q)
  B={im(q,g)for g in H};Q-=B
  weights=[sum((x&f).bit_count()%2 for x in (*a,*q))for f in range(1,16)]
  if min(weights)<4:continue
  rows.append({'active':a,'inactive':q,'weights':weights,'total_orbit':O*len(B)})
  n+=1;raw+=O*len(B);cases[tuple(sorted(Counter(q).values()))]+=1
 print(a,n,raw,dict(cases));count+=n
print('TOTAL',count)
open(f'binary425-D482-B-fibre{k}-basis-code-orbits.json','w').write(json.dumps(rows,separators=(',',':'))+'\n')
with open(f'binary425-D482-B-fibre{k}-basis-code-orbits.txt','w') as f:
 for x in rows: f.write(' '.join(map(str,(*x['active'],*x['inactive'])))+'\n')
