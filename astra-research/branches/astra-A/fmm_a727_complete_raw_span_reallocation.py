"""Exact minimum-one saving test for arbitrary paid raw rank-one paired reallocation."""
import json,itertools,collections
F=json.load(open('FMM-A726-coloop-component-complete-census.json'));G=json.load(open('FMM-A700-all-projected-atoms-raw-audit.json'))
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def basis(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return B
def rem(v,B):
 for i,x in sorted(B.items(),reverse=True):
  if v>>i&1:v^=x
 return v
def ker(V):
 B={};K=[]
 for j,w in enumerate(V):
  t=1<<j
  while w:
   k=w.bit_length()-1
   if k not in B:B[k]=(w,t);break
   z,c=B[k];w^=z;t^=c
  if not w:K.append(t)
 return K
out=[]
for case in F:
 b,a=case['block'],case['axis'];z='uvw'[a];P=next(q for q in G if [q['block'],q['axis']]==[b,a]);assert P['status']=='unsatisfiable'
 R=[mask(u['support'])for u in P['profiles']if u['raw_rank']==1]
 ans=[];hits=[]
 for C in case['component_profiles']:
  I=C['ids'];m=len(I);active=mask(I)
  P0=[M for M in R if M&active];assert all(M&active==M for M in P0)
  V=[bt(O[z][i])for i in I];free_null=ker(V);assert len(free_null)==C['literal_nullity']
  Y=basis(mask(i for i,u in enumerate(V)if u>>j&1)for j in range(len(O[z][0])));assert len(Y)==m-len(free_null)
  def into(y):return mask(i for i,j in enumerate(I)if y>>j&1)
  P0=list(map(into,P0));H=[0]
  for s in free_null:H+=list(u^s for u in H)
  res=[]
  for h in H[1:]:
   L=[u for u in P0 if not ((u&h).bit_count()%2)]
   B=basis(L)
   if not any(rem(y,B)for y in Y.values()):res.append(dict(dual=h,available_atoms=L,span_dimension=len(B)))
  if res:hits.append(dict(component=I,reductions=res))
  ans.append(dict(component=I,rankone_count=len(P0),hyperplanes_tested=len(H)-1,available_reductions=len(res)))
 print(b,a,'components',len(ans),'hyperplanes',sum(x['hyperplanes_tested']for x in ans),'raw reallocation reductions',len(hits),flush=True)
 out.append(dict(block=b,axis=a,profiles=ans,reductions=hits))
with open('FMM-A727-complete-raw-span-reallocation.json','x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
