"""Simultaneous wide rational exchanges across disjoint native pair-space components."""
import collections,itertools,json,math,random
from fractions import Fraction as Q
N='FMM-A675-native-signed-aligned-full-313-exact.json'
O=json.load(open(N));T=list(zip(*(list(map(tuple,O[k]))for k in 'uvw')))
F=json.load(open('FMM-A876-complete-rational-dyad-atlas-free1.json'))
truth={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
def expand(T):
 A=collections.Counter()
 for W in T:
  X=[[(i,x)for i,x in enumerate(v)if x]for v in W]
  for (i,u),(j,v),(k,w) in itertools.product(*X):A[i,j,k]+=u*v*w
 return {i:v for i,v in A.items()if v}
def norm(V):
 h=math.gcd(*V)
 if next(x for x in V if x)<0:h=-h
 return tuple(x//h for x in V)
G=collections.defaultdict(list)
for W in F['families']:
 for (u,v),R in zip(itertools.product(W['u_basis'],W['v_basis']),W['generators']):
  if len(R)!=15:continue
  C={j:Q(x)for j,x in R};I=tuple(sorted(C))
  G[I].append((norm(u),norm(v),C))
H=sorted(G);assert all(not set(a)&set(b)for a,b in itertools.combinations(H,2))
K=[]
for S in H:
 I=[]
 for u,v,C in G[S]:
  for j,c in C.items():
   if abs(c)!=1:I.append((u,v,C,j))
 if not I:I=[(u,v,C,j)for u,v,C in G[S]for j in C]
 K.append(I)
print('wide disjoint groups',len(H),'nonunit-preferred options',list(map(len,K)),flush=True)
rng=random.Random(137022);J=set();out=[]
for ix in range(18):
 A=tuple(rng.randrange(len(L))for L in K)
 if A in J:continue
 J.add(A);W=T.copy();trace=[]
 for i,L in zip(A,K):
  u,v,C,j=L[i];c=C[j];z=T[j][1]
  W[j]=(u,tuple(Q(x)/c for x in z),v)
  for k,w in C.items():
   if k==j:continue
   V=list(T[k]);V[1]=tuple(x-w*y/c for x,y in zip(V[1],z));W[k]=tuple(V)
  trace.append(dict(support=sorted(C),pivot=j,divisor=str(c)))
 assert expand(W)==truth
 f=f'FMM-A881-exact-Q-313-wide-multiexchange-seed{len(out)}.json'
 with open(f,'x')as file:
  json.dump(dict(n=O['n'],m=len(W),**{s:[[str(x)for x in v]for v in V]for s,V in zip('uvw',zip(*W))}),file,separators=(',',':'));file.write('\n')
 out.append(dict(path=f,trace=trace,changed=sum(a!=b for a,b in zip(T,W))))
print('verified wide rational seeds',len(out),'changed support',sorted(set(v['changed']for v in out)),flush=True)
with open('FMM-A881-disjoint-wide-rational-seed-exchange.json','x')as file:
 json.dump(dict(dyad_free_axis=1,wide_components=H,seeds=out),file,indent=2);file.write('\n')
