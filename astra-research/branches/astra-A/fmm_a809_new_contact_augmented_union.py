"""Full GF(2) replay and rank-one coordinate dictionaries from genuinely different 313 seeds."""
import argparse,collections,hashlib,itertools,json
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('stem',default='FMM-A782-active-seed-union',nargs='?')
p.add_argument('--glob',default='FMM-A781-rank-preserving-active-escape-free0-depth*-seed*.json')
a=p.parse_args()
D=[49,63,63]
native=Path('FMM-A675-native-signed-aligned-full-313-exact.json')
paths=[native,*sorted(Path('.').glob(a.glob)),Path('FMM-A804-new-crossing-fixed-contact-exact-F2-313.json')]
def flatten(X,sz):
 assert len(X)==sz
 return sum((c&1)<<i for i,c in enumerate(X))
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def outer(u,v,n):
 return sum(v<<(i*n)for i in bits(u))
def read(p):
 W=json.load(p.open());assert len(W['u'])==len(W['v'])==len(W['w'])==313
 return list(zip(*[[flatten(V,D[j])for V in W[s]]for j,s in enumerate('uvw')]))
def independent_replay(W):
 # Evaluate bilinear map on all (row,k) × (k',column) basis inputs.
 T=[[0]*D[1] for _ in range(D[0])]
 for u,v,w in W:
  assert u and v and w
  for x,y in itertools.product(bits(u),bits(v)):T[x][y]^=w
 assert all(T[7*i+k][9*l+j]==((1<<(7*j+i))if k==l else 0)
     for i,k,l,j in itertools.product(range(7),range(7),range(7),range(9)))
 return hashlib.sha256(repr(T).encode()).hexdigest()
L=[read(f)for f in paths];H=[independent_replay(W)for W in L];assert len(set(H))==1
def red(x,B):
 c=0
 for j,(v,g) in sorted(B.items(),reverse=True):
  if x>>j&1:x^=v;c^=g
 return x,c
out=[]
for k in range(3):
 i,j=[x for x in range(3)if x!=k]
 V=[list(dict.fromkeys((w[i],w[j])for w in W))for W in L]
 W=list(dict.fromkeys(q for U in V for q in U))
 assert len(V[0])==313 and W[:313]==V[0]
 B={};Q=[];Y=[]
 for u,v in W:
  x=outer(u,v,D[j]);y,c=red(x,B)
  if y:
   b=y.bit_length()-1
   g=1<<len(Q);B[b]=y,c^g;Q.append((u,v));c=g
  Y.append((u,v,c))
 for u,v,c in Y:
  assert not red(outer(u,v,D[j]),B)[0]
  zz=0
  for h in bits(c):zz^=outer(*Q[h],D[j])
  assert zz==outer(u,v,D[j])
 U=list(range(len(Q)))
 def root(j):
  while U[j]!=j:j=U[j]
  return j
 for u,v,c in Y:
  S=list(bits(c))
  if len(S)>1:
   for q in S[1:]:U[root(q)]=root(S[0])
 C=collections.defaultdict(list)
 for q in range(len(Q)):C[root(q)].append(q)
 G=collections.defaultdict(list)
 for i0,(u,v,c) in enumerate(Y):G[root(c.bit_length()-1)].append(i0)
 comps=[]
 for i0,S in sorted(C.items(),key=lambda x:-len(x[1])):
  R=[t for t in S if t<313]
  Z={};rows=[L[0][q][k]for q in R]
  d=0
  for x in rows:
   while x:
    j0=x.bit_length()-1
    if j0 in Z:x^=Z[j0]
    else:d+=1;Z[j0]=x;break
  comps.append(dict(coordinates=S,atoms=G[i0],old_count=len(R),target_output_rank=d,
                    excess=len(R)-d,outside=len(S)-len(R)))
 D0=dict(axis=k,rank=len(Q),raw_pairs=len(W),new_pairs=len(W)-313,basis=[[str(u),str(v)]for u,v in Q],
   atoms=[[str(u),str(v),str(c)]for u,v,c in Y],components=comps)
 print('axis',k,'basis rank',len(Q),'atoms',len(W),'nontrivial comps',
       [(len(c['coordinates']),len(c['atoms']),c['old_count'],c['target_output_rank'],c['outside'])
        for c in comps if len(c['coordinates'])>1],flush=True)
 out.append(D0)
with open(a.stem+'.json','x')as f:json.dump(dict(seeds=[str(x)for x in paths],operator_sha=H[0],axes=out),f,separators=(',',':'));f.write('\n')
print('verified independently',len(L),'exact literal GF2 313 schemes',H[0],flush=True)
