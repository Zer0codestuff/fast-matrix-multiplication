from fractions import Fraction as F
import random,json
rng=random.Random(712025)
def inv(a):
 n=len(a); b=[[F(a[i][j]) for j in range(n)]+[F(i==j) for j in range(n)] for i in range(n)]
 for k in range(n):
  t=next(i for i in range(k,n) if b[i][k]);b[k],b[t]=b[t],b[k]
  u=b[k][k];b[k]=[v/u for v in b[k]]
  for i in range(n):
   if i!=k and b[i][k]:
    u=b[i][k];b[i]=[x-u*y for x,y in zip(b[i],b[k])]
 return [row[n:] for row in b]
def mv(a,x):
 return [sum((v*w for v,w in zip(row,x)),F(0)) for row in a]
def power(m,k): return F(m**k) if k>=0 else F(1,m**(-k))
stats=dict(graphs=0,shift_partitions=0,outer=0,inner=0,padding=0,padding_nonself=0,diameter=0,gap=0,partial=0,partial_missing=0,geometric=0,decoded_errors=0)
for k in range(72):
 n=2+k%11; s=3+k%8
 # sparse heavy-kill paths, sometimes disconnected or with cycles and heterogeneous edges
 a=[[0]*n for _ in range(n)]
 for i in range(n):
  for j in range(i):
   if (i==j+1 and (k%4!=0 or i%4!=0)) or (k%4==1 and rng.randrange(7)==0):
    a[i][j]=a[j][i]=-rng.choice([1,1,2,7,9,23])
 for i in range(n): a[i][i]=-sum(a[i])+rng.choice([1,2,4,19,53,61,97])
 U=max(64,max(abs(x) for row in a for x in row)); M=n*U; G=inv(a)
 f=(n-1).bit_length(); E=power(M,-2*s-7)
 stats['graphs']+=1
 allpairs=[]
 # Include close and separated shifts; a uniform exceptionally separated centre.
 for t in range(14):
  if t==0: beta=[0]*n
  elif t==1: beta=[0]*n;beta[k%n]=2*s+40
  elif t<=5: beta=[rng.randrange(0,7) for _ in range(n)]
  else: beta=[rng.randrange(0,2*s+30) for _ in range(n)]
  B=max(beta); g=2*s+7
  w=[power(M,z) for z in beta]
  y=mv(G,w)
  bits=[[mv(G,[w[j] if j>>b&1==h else 0 for j in range(n)]) for h in range(2)] for b in range(f)]
  Y=[v+E*rng.choice([-1,1]) for v in y]
  Z=[[[v+E*rng.choice([-1,1]) for v in z] for z in pair] for pair in bits]
  W=[[] for _ in range(n)];V=[[] for _ in range(n)]
  for i in range(n):
   choices=[[h for h in range(2) if Z[b][1-h][i] <= Y[i]/M] for b in range(f)]
   assert all(len(c)<=1 for c in choices)
   outer=all(len(c)==1 for c in choices)
   j=sum(c[0]<<b for b,c in enumerate(choices)) if outer else -1
   if outer and j<n:
    W[j].append(i);stats['outer']+=1
    assert G[i][j]*w[j]>=y[i]/2
    assert G[i][j]>=power(M,2-beta[j]-4)
    if all(Z[b][1-(j>>b&1)][i]<=power(M,-2*s-4)*Y[i] for b in range(f)):
     V[j].append(i);stats['inner']+=1
   order=sorted(range(n),key=lambda j:G[i][j]*w[j],reverse=True)
   j0=order[0]
   if G[i][j0]*w[j0]>=power(M,g)*G[i][order[1]]*w[order[1]]:
    assert i in V[j0];stats['gap']+=1
   stats['decoded_errors']+=2*f+1
  for j in range(n):
   for i in V[j]:
    for l in range(n):
     if G[i][l]>=power(M,2-s):
      assert l in W[j];stats['padding']+=1
      if i!=l: stats['padding_nonself']+=1
   for i in W[j]:
    for l in W[j]:
     assert G[i][l]>=power(M,2-2*B-8);stats['diameter']+=1
   if V[j]: allpairs.append((V[j],W[j]))
  stats['shift_partitions']+=1
 # guarantee full cover as a fixture using separate one-winner shifts per component vertex;
 # actual random success is proved in the text, this only tests downstream literal partial action.
 # If a few uncovered vertices remain, include their exact probability ball with sufficient diameter.
 covered={i for v,w in allpairs for i in v}
 for i in range(n):
  if i not in covered: allpairs.append(([i],[j for j in range(n) if G[i][j]>=power(M,2-s)]))
 for _ in range(7):
  S=sorted(rng.sample(range(n),rng.randrange(1,n+1)))
  I=set(rng.sample(S,rng.randrange(1,len(S)+1)))
  H=sorted(set(S)&{i for v,w in allpairs if set(w)&I for i in v})
  assert I<=set(H)
  d=[F(rng.randrange(1,10),10) if i in I else F(0) for i in S]
  x=mv(inv([[a[i][j] for j in S]for i in S]),d)
  xx=mv(inv([[a[i][j] for j in H] for i in H]),[d[S.index(i)] for i in H])
  z=dict(zip(H,xx));bound=n*power(M,2-s)
  for i,v in zip(S,x):
   assert 0<=v-z.get(i,0)<=bound
   stats['partial']+=1
   if i not in H:stats['partial_missing']+=1
for s in range(1,32):
 g=2*s+7;q=F(1,1<<(4*(g+1)-1).bit_length())
 assert F(1,8*(g+1))<=q<=F(1,4*(g+1))
 for T in (0,1,2,19,61):
  assert (1-q)**(T+g+1)>=(1-q)**T*F(3,4)
  stats['geometric']+=1
assert stats['padding_nonself']>0 and stats['gap']>0 and stats['partial_missing']>0
print(json.dumps(stats,sort_keys=True))
