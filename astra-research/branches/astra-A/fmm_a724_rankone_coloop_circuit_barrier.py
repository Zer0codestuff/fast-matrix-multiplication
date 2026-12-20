"""Unique-circuit thaw barriers via adaptive separators and the complete paired rank-one census."""
import json,itertools,collections
F=json.load(open('FMM-A720-dependency-prerequisite-for-unrestricted-thaw.json'))
G=json.load(open('FMM-A700-all-projected-atoms-raw-audit.json'))
H=json.load(open('FMM-A723-adaptive-separator-safe-envelope.json'))
out=[]
for case in H:
 if case['within_physical_safe_pair_span']:continue
 b,a=case['block'],case['axis']
 V=next(q for q in F if [q['block'],q['axis']]==[b,a])
 W=next(q for q in G if [q['block'],q['axis']]==[b,a]);assert W['status']=='unsatisfiable'
 S=[set(Q['support'])for Q in W['profiles']if Q['raw_rank']==1]
 R=[]
 for L in [V['dependent_pairs'],V['simple_three_circuits']]:
  closed=[];open0=[]
  for h in L:
   H0=set(h);E=[sorted(H0&u)for u in S if (n:=len(H0&u)) and not n%2]
   if E:open0.append(dict(circuit=h,rankone_even_patterns=sorted(set(map(tuple,E)))))
   else:closed.append(h)
  R.append(dict(closed=closed,remaining=open0))
 print(b,a,'2-circuits',len(R[0]['closed']),len(R[0]['remaining']),'3-circuits',len(R[1]['closed']),len(R[1]['remaining']),flush=True)
 out.append(dict(block=b,axis=a,results=R))
with open('FMM-A724-rankone-coloop-circuit-barrier.json','x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
