"""Exploit connectivity of all raw rank-one supports to census relevant dependent circuits of any size."""
import json,itertools,collections,argparse
p=argparse.ArgumentParser();p.add_argument('--nullity-max',type=int,default=19);a=p.parse_args()
F=json.load(open('FMM-A720-dependency-prerequisite-for-unrestricted-thaw.json'))
G=json.load(open('FMM-A700-all-projected-atoms-raw-audit.json'))
Z=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
def mask(X):return sum(1<<j for j in X)
def xsum(G):
 x=0
 for u in G:x^=u
 return x
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def add(x,V):
 while x:
  i=x.bit_length()-1
  if i not in V:V[i]=x;return 1
  x^=V[i]
 return 0
def ker(W):
 C={};K=[]
 for v,w in W:
  x=1<<v
  while w:
   i=w.bit_length()-1
   if i not in C:C[i]=(w,x);break
   u,y=C[i];w^=u;x^=y
  if not w:K.append(x)
 return K
out=[]
for case in F:
 b=case['block'];ax=case['axis'];z='uvw'[ax];C0=next(q for q in G if [q['block'],q['axis']]==[b,ax])
 R0={h:int(q)for q,ids in case['quotient_groups'].items()for h in ids};O0={h:bt(Z[z][h])for h in R0}
 raw=[U['support']for U in C0['profiles']if U['raw_rank']==1 and len(U['support'])>1]
 P={h:h for h in R0}
 def root(x):
  while P[x]!=x:x=P[x]
  return x
 for h in raw:
  r=root(h[0])
  for j in h[1:]:P[root(j)]=r
 G0=collections.defaultdict(list);S=collections.defaultdict(list)
 for i in R0:G0[root(i)].append(i)
 for h in raw:
  x=root(h[0]);assert all(root(j)==x for j in h);S[x].append(mask(h))
 result=[];allcirc=collections.Counter();pos=[];undecided=[]
 for g,H in sorted(G0.items(),key=lambda x:-len(x[1])):
  if len(H)==1:continue
  C=ker((i,R0[i])for i in H);K=ker((i,O0[i])for i in H)
  n=len(C);d=len(K);VV=[]
  if n>a.nullity_max:undecided.append(dict(ids=H,exterior_nullity=n,literal_nullity=d));continue
  X=[0]
  for u in C:X+=list(v^u for v in X)
  # A nonzero binary kernel word is a circuit iff its support contains no smaller kernel word.
  mask_by_size=collections.defaultdict(list)
  for v in X[1:]:mask_by_size[v.bit_count()].append(v)
  minimum=[]
  for k,AA in sorted(mask_by_size.items()):
   # Circuits need only be compared with previously located smaller minimal supports.
   add0=[x for x in AA if all(x&v!=v for v in minimum)]
   minimum+=add0
   for M in add0:
    allcirc[k]+=1;B={};A=[]
    for h in S[g]:
     y=M&h
     if y and not y.bit_count()%2 and add(y,B):A.append(list(bits(h)))
    if len(B)==k-1:
     h=list(bits(M));t=dict(circuit=h,raw_relation=not xsum(O0[i]for i in h),atom_basis=A)
     pos.append(t);VV.append(t)
  result.append(dict(ids=H,exterior_nullity=n,literal_nullity=d,certified_circuits=len(minimum),full_pattern_circuits=VV))
 print(b,ax,'components',collections.Counter(len(c)for c in G0.values()),'circuits',dict(allcirc),
  'undecided',[(len(c['ids']),c['exterior_nullity'])for c in undecided],'full restriction',len(pos),'raw solutions',sum(x['raw_relation']for x in pos),flush=True)
 out.append(dict(block=b,axis=ax,component_sizes=[len(c)for c in G0.values()],component_profiles=result,circuit_histogram=allcirc,
  unresolved_components=undecided,all_full_pattern_circuits=pos))
with open('FMM-A726-coloop-component-complete-census.json','x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
