"""Global fixed paired-span minimum test from the complete raw rank-one census."""
import collections,itertools,json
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
for a,z in enumerate('uvw'):
 F=json.load(open(f'FMM-A735-full-physical-raw-rankone-axis{a}-min1-seed2.json'));assert F['status']=='unsatisfiable'
 S=[q['anchors']for q in F['verified_solutions']];D=[mask(H)for H in S]
 P=list(range(313))
 def root(i):
  while P[i]!=i:i=P[i]
  return i
 for H in S:
  r=root(H[0])
  for i in H[1:]:P[root(i)]=r
 G=collections.defaultdict(list)
 for i in range(313):G[root(i)].append(i)
 ans=[];hits=[]
 for H in G.values():
  B=mask(H);C=[u for u in D if u&B];assert all(u&B==u for u in C)
  W=[bt(O[z][i])for i in H];K=ker(W);N=len(H)
  assert len(K)<19
  Y=basis(mask(i for i,w in enumerate(W)if w>>j&1)for j in range(len(O[z][0])));assert len(Y)==len(H)-len(K)
  WW=[mask(i for i,j in enumerate(H)if v>>j&1)for v in C]
  X0=[0]
  for x in K:X0+=list(x^y for y in X0)
  V=[]
  for x in X0[1:]:
   J=[w for w in WW if not (x&w).bit_count()%2];E=basis(J)
   if not any(rem(y,E)for y in Y.values()):V.append(dict(codim1_mask=x,rank=len(E),atoms=J))
  if V:hits.append(dict(component=H,reductions=V))
  ans.append(dict(component=H,rankone_count=len(C),hyperplanes=len(X0)-1,reductions=V))
 print(a,'raw rank1',len(S),'components',collections.Counter(len(H)for H in G.values()),'hyperplanes',sum(x['hyperplanes']for x in ans),'reductions',len(hits),flush=True)
 out.append(dict(axis=a,components=ans,reductions=hits))
with open('FMM-A739-full-raw-span-hyperplane-census.json','x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
