"""Exact intrinsic rank test for every literal rank-two four-helper family."""
import collections,itertools,json
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def xsum(G):
 x=0
 for u in G:x^=u
 return x
def basis(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return B
def rank(V):return len(basis(V))
def coordinates(V):
 B={};R=[]
 for v in V:
  t=0
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v,1<<len(B);t^=1<<(len(B)-1);break
   p,w=B[i];v^=p;t^=w
  R.append(t)
 return len(B),R
def rem(v,B):
 for i,x in sorted(B.items(),reverse=True):
  if v>>i&1:v^=x
 return v
R=[]
for a in range(3):
 G=collections.defaultdict(list);zz='uvw'[a];V=[bt(t)for t in O[zz]]
 for i,x in enumerate(V):G[x].append(i)
 planes=set(tuple(sorted((u,v,u^v)))for u,v in itertools.combinations(G,2))
 H=set()
 for u,v,w in planes:
  I=sorted(G.get(u,[])+G.get(v,[])+G.get(w,[]))
  H.update(h for h in itertools.combinations(I,4)if len(set(V[i]for i in h))>=2)
 counts=collections.Counter();hits=[];hard=[]
 for H0 in sorted(H):
  D,F=zip(*[coordinates([bt(O[k][i])for i in H0])for k in 'uvw'])
  F=list(zip(*F));flat=[]
  for k in range(3):
   u,v=[j for j in range(3)if j!=k]
   A=[xsum(sum(y[v]<<(i*D[v])for i in bits(y[u]))for y in F if y[k]>>j&1)for j in range(D[k])]
   flat.append(rank(A))
  if max(flat)>=4:
   counts['by flattening']+=1;continue
  assert max(flat)==3
  k,l=[j for j in range(3)if j!=a]
  N=[xsum(sum(y[l]<<(i*D[l])for i in bits(y[k]))for y in F if y[a]>>j&1)for j in range(D[a])]
  assert len(N)==2
  B=[(u,v,sum(v<<(i*D[l])for i in bits(u)))for u,v in itertools.product(range(1,1<<D[k]),range(1,1<<D[l]))]
  hit=None
  for P in itertools.combinations(B,3):
   A0=basis([v for u,w,v in P])
   if not any(rem(n,A0)for n in N):
    hit=P;break
  hard.append(dict(helpers=H0,flatten_ranks=flat,hit=hit))
  if hit:hits.append(hard[-1])
 print(a,len(H),counts,'nonflattening',len(hard),'true rank3',len(hits),flush=True)
 R.append(dict(axis=a,exact_all=len(H),flattenings=counts,hard=hard,hits=hits))
with open('FMM-A733-intrinsic-four-helper-pencils.json','x')as file:json.dump(R,file,separators=(',',':'));file.write('\n')
