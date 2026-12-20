from itertools import combinations_with_replacement,combinations,permutations
from pathlib import Path
import json
G=[]
for a,b,c in permutations(range(1,8),3):
 if c==a^b:continue
 G.append([((a if j&1 else 0)^(b if j&2 else 0)^(c if j&4 else 0))for j in range(8)])
assert len(G)==168
def cset(S):return min(tuple(sorted(g[x]for x in S))for g in G)
def canon(P,Q):return min((tuple(sorted(g[x]for x in P)),tuple(sorted(g[x]for x in Q)))for g in G)
R={}
for x in json.load(open('binary425-D486-A-fibre2-projected-code-orbits.json')):
 S=cset(x['active']+x['remaining']);R.setdefault(S,set()).add(canon(x['active'],x['remaining']))
all_=set()
for S in combinations_with_replacement(range(1,8),11):
 if all(sum((u&a).bit_count()%2 for a in S)>=5 for u in range(1,8)):all_.add(cset(S))
print('unmarked',len(all_),'D486 unmarked',len(R),'missing',all_-R.keys(),'extra',R.keys()-all_)
assert set(R)==all_
for S in sorted(all_):
 # Only one functional with at least one guaranteed basis choice is needed:
 # if all 5-subsets of its active list are among the D486 layouts, whichever
 # five independent B-side factors exist can be chosen. Weight5 fixes them all.
 n=min(sum((u&a).bit_count()%2 for a in S)for u in range(1,8));ok=[]
 for f in range(1,8):
  J=[i for i,a in enumerate(S) if (a&f).bit_count()%2]
  if len(J)!=n:continue
  Q=set()
  for ii in combinations(J,5):
   K=set(ii);Q.add(canon([S[i]for i in ii],[S[i]for i in range(11)if i not in K]))
  if Q<=R[S]:ok.append((f,len(Q)))
 print(S,'minimum',n,'chart orbits',len(R[S]),'sufficient',ok)
 assert ok
print('ALL COVERED')
