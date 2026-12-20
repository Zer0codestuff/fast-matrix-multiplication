"""Find rank savings via helper circuits, or certify rank-one coloops fail to span the circuit."""
import json,itertools,collections
F=json.load(open('FMM-A720-dependency-prerequisite-for-unrestricted-thaw.json'))
G=json.load(open('FMM-A700-all-projected-atoms-raw-audit.json'))
Z=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
def mask(X):return sum(1<<j for j in X)
def xsum(G):
 x=0
 for u in G:x^=u
 return x
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def add(x,V):
 while x:
  i=x.bit_length()-1
  if i not in V:V[i]=x;return 1
  x^=V[i]
 return 0
L=[]
for C in F:
 b=C['block'];a=C['axis'];z='uvw'[a];W=next(q for q in G if [q['block'],q['axis']]==[b,a]);assert W['status']=='unsatisfiable'
 S=[(mask(y['support']),y['support'])for y in W['profiles']if y['raw_rank']==1 and len(y['support'])>1]
 D={int(x):v for x,v in C['quotient_groups'].items()};P=collections.defaultdict(list)
 for u,v in itertools.combinations(sorted(D),2):P[u^v].append((u,v))
 Q=set()
 for V in P.values():
  for (u,v),(x,y) in itertools.combinations(V,2):
   assert len(set((u,v,x,y)))==4
   Q.add(tuple(sorted((u,v,x,y))))
 R4=set(tuple(sorted(h))for x in Q for h in itertools.product(*(D[i]for i in x)))
 cases=[C['dependent_pairs'],C['simple_three_circuits'],sorted(R4)]
 out=[];F0={i:bt(x)for i,x in enumerate(Z[z])}
 for k,CC in enumerate(cases,2):
  cc=[];hist=collections.Counter();sat=[];processed=0
  for h in CC:
   M=mask(h);V={};basis=[]
   for n,s in S:
    w=n&M;pop=w.bit_count()
    if not pop or pop%2:continue
    if add(w,V):basis.append(s)
   v=len(V);assert v<k
   raw_relation=not xsum(F0[i]for i in h)
   hist[v,raw_relation]+=1
   if v==k-1:
    cc.append(dict(circuit=h,raw_relation=raw_relation,rankone_basis_support=basis))
    if raw_relation:sat.append(cc[-1])
   processed+=1
  assert processed==len(CC)
  print(b,a,k,'circuits',len(CC),'full circuit restriction rank',len(cc),'exact reallocation',len(sat),'hist',dict(hist),flush=True)
  out.append(dict(circuit_size=k,count=len(CC),full_pattern_rank=cc,complete_raw_reallocation=sat,
    other_patterns_hist=[list(t)+[v]for t,v in sorted(hist.items())]))
 L.append(dict(block=b,axis=a,cases=out))
with open('FMM-A725-simple-helper-circuit-reallocation.json','x')as file:json.dump(L,file,separators=(',',':'));file.write('\n')
