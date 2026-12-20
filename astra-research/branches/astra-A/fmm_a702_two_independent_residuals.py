"""Close equal grades directly and find exact linear-matroid-union density in the remaining pairs."""
import json,collections,itertools,random
F=json.load(open('FMM-A701-two-independent-exit-retractions.json'))
G=json.load(open('FMM-A693-dyad-one-wing-independent-bit.json'))
def bits(x):return sum(1<<j for j in x)
def raw_basis(V):
 H={}
 for i,x in V:
  c=1<<i
  while x:
   p=x.bit_length()-1
   if p not in H:H[p]=(x,c);break
   x0,c0=H[p];x^=x0;c^=c0
 return H
def deps(x,H):
 c=0
 while x:
  p=x.bit_length()-1
  if p not in H:return None
  x0,c0=H[p];x^=x0;c^=c0
 return c
def union(V):
 n=len(V);I=[set(),set()]
 while True:
  H=[raw_basis((i,V[i][s])for i in I[s])for s in (0,1)]
  assert list(map(len,I))==list(map(len,H))
  R=set(range(n))-I[0]-I[1]
  path={i:None for i in R};Q=collections.deque(R);target=None
  while Q and target is None:
   i=Q.popleft()
   for s in (0,1):
    if i in I[s]:continue
    z=deps(V[i][s],H[s])
    if z is None:target=(i,s);break
    while z:
     b=z&-z;j=b.bit_length()-1;z^=b
     if j not in path:path[j]=(i,s);Q.append(j)
  if target is None:
   U=sorted(path)
   p=[len(raw_basis((i,V[i][s])for i in U))for s in (0,1)]
   assert len(U)-sum(p)==len(R)
   return [sorted(a)for a in I],U,p
  z,s=target
  while path[z]is not None:
   j,t=path[z];I[t].remove(z);I[t].add(j);I[s].add(z);z,s=j,t
  if path[target[0]]is None:I[s].add(z)
  assert I[0].isdisjoint(I[1])
def brute(V):
 n=len(V)
 return all(len(raw_basis((i,V[i][0])for i in Z))+len(raw_basis((i,V[i][1])for i in Z))>=len(Z)for q in range(n+1)for Z in itertools.combinations(range(n),q))
rng=random.Random(8011)
for n in range(1,9):
 for rep in range(160):
  V=[(rng.randrange(16),rng.randrange(16))for _ in range(n)]
  g,J,r=union(V);assert (not J)==brute(V)
R=[]
for C in F:
 B=C['block'];a=C['axis'];D=next(x for x in G if [x['block'],x['free_axis']]==[B,a]);F0={i:(bits(u),bits(v))for i,u,v in D['reduced_anchor_pair_factors']}
 out=[];diag=0;ok=0
 for Q in C['open_pairs']:
  H1,H2=Q['supports'];H=sorted(set(H1+H2))
  if H1==H2:
   Z=C['nontrivial'][Q['i']]
   assert Z['r']in list(map(len,Z['ambient']))
   diag+=1;continue
  C0,J,r=union([F0[i]for i in H]);Y=[H[i]for i in J]
  if not Y:ok+=1;continue
  out.append(dict(ids=[Q['i'],Q['j']],supports=Q['supports'],density_witness=Y,witness_ranks=r,directions=Q['projected']))
 print(B,a,'identical',diag,'union-safe',ok,'residual',len(out),flush=True)
 for W in out:print(' ',W['ids'],list(map(len,W['supports'])),len(W['density_witness']),W['witness_ranks'],flush=True)
 R.append(dict(block=B,axis=a,identical_closed=diag,union_closed=ok,open_pairs=out))
with open('FMM-A702-two-independent-residuals.json','x')as f:json.dump(R,f,indent=2);f.write('\n')
