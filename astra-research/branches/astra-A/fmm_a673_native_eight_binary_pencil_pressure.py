"""Use rank-distance from idempotency in 2D pencils, coupled to the same compressed color counts."""
import json,itertools,collections,time,sys
from fmm_a478_coupled_macro_substitution_closure import rank

D=json.load(open('FMM-A648-native-eight-exact-modal-slice-pressure.json'))
U={tuple(I)for I in json.load(open('FMM-A667-native-eight-retracted-exterior-raw-audit.json'))['unresolved']}
E=json.load(open('FMM-A651-native-eight-tight-shared-slice-intersections.json'));Trace={x['case']:x['q_basis']for x in E}
A=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'))['cores'][3]['canonical_slots']
from fmm_a481_macro_one_block_flag_projection import makemacro
def ix(x):
 while x:
  y=x&-x;yield y.bit_length()-1;x^=y
def add(B,x,y=0):
 while x:
  i=x.bit_length()-1
  if i not in B:B[i]=x,y;return True
  q,r=B[i];x^=q;y^=r
 return False
def solve(B,u):
 t=0
 while u:
  j=u.bit_length()-1;w,v=B[j];u^=w;t^=v
 return t
def prod(A,B):
 W=[]
 for x in A:
  z=0
  for i in ix(x):z^=B[i]
  W.append(z)
 return W
def normalize(F,G):
 B={};I=[]
 for i,f in enumerate(F):
  if add(B,f):I.append(i)
 C={};J=[];Z=[F[i]for i in I]
 for j in range(max((x.bit_length()for x in Z),default=0)):
  x=sum(((x>>j)&1)<<i for i,x in enumerate(Z))
  if add(C,x):J.append(j)
 r=len(I);assert len(J)==r
 Q=[sum(((F[i]>>j)&1)<<k for k,j in enumerate(J)) for i in I]
 P=[sum(((G[i]>>j)&1)<<k for k,j in enumerate(J)) for i in I]
 H={}
 for i,u in enumerate(Q):assert add(H,u,1<<i)
 inv=[solve(H,1<<i)for i in range(r)]
 # Row-matrix multiplication; residual rank is unchanged by transpose conventions.
 X=prod(inv,P);Y=prod(X,X);z=rank([a^b for a,b in zip(X,Y)])
 return r,z,I,J,X
def comp(K,t):
 z=0
 for i in ix(t):z^=K[i]
 return z
def Grass(d):
 E=set()
 for a in range(1,1<<d):
  for b in range(a+1,1<<d):
   c=a^b
   if c<=b:continue
   for x in range(c+1,1<<d):
    if min(x,x^a,x^b,x^c)!=x:continue
    yield a,b,x
def score_count(K,W,H):
 X=[comp(K,t)for t in range(8)]
 L0=[4*H[u]for u in X]
 L=[]
 for h in range(1,8):
  q=sorted(X[t]for t in range(1,8)if not ((h&t).bit_count()%2))
  L.append(W[tuple(q)][0])
 return L0,L
def feasible(L,R):
 lim=[31-u for u in R]
 if any(u<0 for u in lim)or sum(lim)<31:return None,1
 A=[0]*7;N=[]
 for q in range(1,8):N.append([i for i in range(7)if (q&(i+1)).bit_count()%2])
 if any(sum(lim[i]for i in X)<L[k+1]for k,X in enumerate(N)):return None,1
 idx=sorted(range(7),key=lambda j:lim[j]);nodes=0
 def search(j,s):
  nonlocal nodes
  nodes+=1
  if j==7:return tuple(A)if s==31 else None
  I=set(idx[j:])
  high=sum(lim[i]for i in I)
  if s>31 or s+high<31:return None
  for k,X in enumerate(N):
   if sum(lim[i]if i in I else A[i]for i in X)<L[k+1]:return None
  a=idx[j]
  for x in range(max(0,31-s-high+lim[a]),min(lim[a],31-s)+1):
   A[a]=x;R=search(j+1,s+x)
   if R is not None:return R
  return None
 return search(0,0),nodes

P=[];started=time.monotonic();cap=int(sys.argv[1])if len(sys.argv)>1 else 48
for i,x in enumerate(D):
 J=[I for I,_ in x['members']if tuple(I)in U]
 if not J:continue
 d,Z,_=makemacro(A,x['rep']);M=list(zip(*Z));F=[[0]*d[0]for _ in range(1<<d[1])]
 for q,L in enumerate(F):
  for a,b,c in M:
   if not (q&b).bit_count()%2:continue
   for p in ix(a):L[p]^=c
 H=[rank(L)for L in F];W={}
 for a in range(1,1<<d[1]):
  for b in range(a+1,1<<d[1]):
   c=a^b
   if c<=b:continue
   G=[]
   for u,v in [(a,b),(b,c),(c,a)]:
    z=normalize(F[u],F[v]);n,s=z[:2];G.append((4*n+2*s,u,v,z))
   W[a,b,c]=max(G,key=lambda z:z[0])
 # Scoped exact support metric if a single tested compression produces inconsistency.
 best=sorted(((sum(score_count(K,W,H)[1]),K)for K in Grass(d[1])),reverse=True)
 L=[]
 if i in Trace:L.append(tuple(Trace[i]))
 L +=[Q for s,Q in best[:min(180,len(best))]if Q not in L]
 cl=False;nn=0;V0=None
 for K in L:
  V,R0=score_count(K,W,H);r,nodes=feasible(V,R0);nn+=nodes
  if r is not None:continue
  cl=True
  V0=dict(basis=K,slice_ranks=V,pencil_lowers=R0,nodes=nodes)
  X=[comp(K,t)for t in range(8)]
  V0['pencil_replays']=[W[tuple(sorted(X[t]for t in range(1,8)if not ((h&t).bit_count()%2)))]for h in range(1,8)]
  break
 print(i,len(J),d,len(best),best[0][0]if best else 0,nn,cl,V0['basis']if cl else None,flush=True)
 P.append(dict(case=i,members=J,closed=cl,witness=V0,tests=len(L)))
 if time.monotonic()-started>cap:break
with open('FMM-A673-native-eight-binary-pencil-pressure.json','x')as f:json.dump(P,f,indent=2);f.write('\n')
