"""Exact degree capacities for minimal-exterior choices in fixed stock binary MM spaces."""
from pathlib import Path
import collections,itertools,json
D=json.load(open('binary425-D115-one-extra-coset-results.json'))['pool']
def maximum(rows):
 Q=collections.defaultdict(list)
 for a,b,z in rows:Q[a].append(b)
 M={}
 def aug(a,seen):
  for b in Q[a]:
   if b in seen:continue
   seen.add(b)
   if b not in M or aug(M[b],seen):M[b]=a;return True
  return False
 return sum(aug(a,set())for a in Q)
for i,r in enumerate(D):
 C={int(x['pivot'][0],16):maximum(x['rows'])for x in r['productive_cosets']}; H=collections.Counter(C.values());E=[];hi=0
 for (a,x),(b,y) in itertools.combinations(C.items(),2):
  z=C.get(a^b,1); q=x+y+z
  if q>hi:hi=q;E=[]
  if q==hi:E.append((a,b,a^b,x,y,z))
 print(i,H,'max pair',sum(sorted(C.values(),reverse=True)[:2]),'triple cap',hi,'top',len(E),'max singleton pair',max(H)+2)
 Path(f'binary425-D405-quota2-stock-max-seed{i}.json').write_text(json.dumps({'matching_histogram':H,'triple_cap':hi,'maximizing_pairs':E},indent=2)+'\n')
