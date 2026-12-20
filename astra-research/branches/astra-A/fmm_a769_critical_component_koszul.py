"""Exact Koszul flattening lower bounds for the hard grade-extension components."""
import json,itertools,collections,argparse,random,time,math
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=80);p.add_argument('--samples',type=int,default=30)
a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=[i for i in range(3)if i!=a.axis]
F=json.load(open(f'FMM-A765-full-critical-grade-span-axis{a.axis}-seed2.json'));assert F['status']=='unsatisfiable'
D=[49,63,63];n=313;e=D[t]
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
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
def compact(W):
 B={};V=[]
 for x in W:
  h=0
  while x:
   i=x.bit_length()-1
   if i not in B:
    z=1<<len(B);B[i]=x,z;h^=z;break
   u,v=B[i];x^=u;h^=v
  V.append(h)
 return len(B),V
T0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')));R=[pair(v[s],v[t])for v in T0]+[int(x,16)for x in F['grade_basis']]
A=[tuple(map(int,t))for t in F['known_atoms']+F['new_atoms']];assert all(pair(u,v)==xsum(R[i]for i in bits(x))for u,v,x in A)
P=list(range(len(R)))
def root(i):
 while P[i]!=i:i=P[i]
 return i
for u,v,x in A:
 H=list(bits(x));r=root(H[0])
 for j in H[1:]:P[root(j)]=r
G=collections.defaultdict(list)
for i in range(len(R)):G[root(i)].append(i)
def koszul(T,dim,ax,proj,p,j):
 b,c=[i for i in range(3)if i!=ax];rb,rc=dim[b],dim[c]
 S=[[0]*rb for _ in range(p)]
 for  A0 in T:
  X=mask(i for i,u in enumerate(proj)if (u&A0[ax]).bit_count()%2)
  for i,q in itertools.product(bits(X),bits(A0[b])):S[i][q]^=A0[c]
 I=[mask(c)for c in itertools.combinations(range(p),j)]
 J={mask(c):i for i,c in enumerate(itertools.combinations(range(p),j+1))}
 W=[]
 for u in I:
  for t in range(rb):
   W.append(xsum(S[i][t]<<(rc*J[u^(1<<i)])for i in range(p)if not (u>>i&1)))
 return len(basis(W))
L=[];t0=time.monotonic();rng=random.Random(301891)
for C in sorted(G.values(),key=lambda z:-len(z)):
 ext=sum(i>=n for i in C)
 if not ext:continue
 ids=[i for i in C if i<n];S=list(zip(*[T0[i]for i in ids]));D0,V=list(zip(*[compact(L0)for L0 in S]));T=list(zip(*V));best=0;record=None;stats=collections.Counter()
 for p0,q in [(3,1),(4,1),(5,2),(6,2),(7,3)]:
  for ax in range(3):
   if p0>D0[ax]:continue
   for j in range(a.samples):
    if time.monotonic()-t0>a.seconds:break
    R=[rng.getrandbits(D0[ax])for _ in range(p0)]
    if len(basis(R))<p0:continue
    q0=koszul(T,D0,ax,R,p0,q);den=math.comb(p0-1,q);lb=(q0+den-1)//den
    stats[p0,ax]=max(lb,stats[p0,ax])
    if lb>best:
     best=lb;record=dict(projection_axis=ax,p=p0,q=q,actual_rank=q0,rank_one_bound=den,projection=R)
     print(a.axis,len(ids),tuple(D0),'best lb',best,record,flush=True)
    if best==len(ids):break
   if best==len(ids):break
  if best==len(ids):break
 print('RESULT',a.axis,len(ids),'external',ext,'dim',D0,'certified',best,flush=True)
 L.append(dict(anchors=ids,external=ext,dimensions=D0,best=best,certificate=record,tested_bound_summary=[[*k,v]for k,v in sorted(stats.items())]))
with open(f'FMM-A769-critical-component-koszul-free{a.axis}.json','x')as file:json.dump(L,file,indent=2);file.write('\n')
