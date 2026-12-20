"""Additive block certificates after one-helper peeling fails."""
import argparse,collections,itertools,json,functools
p=argparse.ArgumentParser();p.add_argument('--width',type=int,default=5);a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));D=[49,63,63]
F=json.load(open(f'FMM-A790-helper-overlap-circuit-cover-w{a.width}.json'));I=F['component']
def bt(V):return sum(1<<j for j,x in enumerate(V)if x%2)
def R(x,B):
 for k,v in sorted(B.items(),reverse=True):
  if x>>k&1:x^=v
 return x
def basis(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i in B:v^=B[i]
   else:B[i]=v;break
 return B
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def dyad(u,v,d):return sum(v<<(d*i)for i in bits(u))
A=[list(map(bt,O[k]))for k in 'uvw'];B=[basis(A[k][j]for j in I)for k in range(3)]
for ax in range(3):
 i,j=[x for x in range(3)if x!=ax]
 assert len(basis(dyad(u,v,D[j])for u,v in zip(A[i],A[j])))==313
C=[[R(x,b)for x in row]for row,b in zip(A,B)]
def step(Q,remain):
 A0=[basis(C[k][j]for j in remain)for k in range(3)]
 Z=[[R(C[k][j],A0[k])for j in Q] for k in range(3)];h=len(Q)
 for k in range(3):
  b,c=[x for x in range(3)if x!=k]
  if len(basis(Z[k]))!=h:continue
  for mask in range(1<<h):
   U=[i for i in range(h)if mask>>i&1]
   V=[i for i in range(h)if not mask>>i&1]
   if len(basis(A[b][Q[i]]for i in U))!=len(basis(Z[b][i]for i in U)):continue
   if len(basis(A[c][Q[i]]for i in V))!=len(basis(Z[c][i]for i in V)):continue
   return k,mask
 return None
def lift(S):
 @functools.lru_cache(maxsize=None)
 def dfs(S):
  if not S:return []
  for h in range(1,len(S)+1):
   for Q in itertools.combinations(S,h):
    L=tuple(j for j in S if j not in Q)
    W=step(Q,L)
    if W is None:continue
    V=dfs(L)
    if V is not None:return [[Q,L,W],*V]
  return None
 return dfs(tuple(sorted(S)))
Z=collections.defaultdict(list);P=collections.defaultdict(list)
for S in F['minimum_closures']:
 W=lift(S)
 if W is None:Z[len(S)].append(S)
 else:P[len(S)].append([S,W])
for i in sorted(set(Z)|set(P)):
 print(i,'closed minima',len(P[i]),'open',len(Z[i]),Z[i][:25],flush=True)
with open(f'FMM-A791-helper-minimal-closures-batch-w{a.width}.json','x')as f:
 json.dump(dict(packet=I,width=a.width,paired_ranks=[313]*3,open=Z,closed=P),f,separators=(',',':'));f.write('\n')
