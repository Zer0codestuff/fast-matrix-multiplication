"""Small-nullity U-axis code constraints on any exact GF(2) decomposition of the active tensor."""
import argparse,collections,itertools,json,time
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=30);p.add_argument('--budget',type=int,default=700000);a=p.parse_args()
ax=1;D=[49,63,63]
F=json.load(open('FMM-A772-packed-flags-a783-saturated-free1.json'))['components'][0]
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json')); I=F['original']
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def xr(V):
 r=0
 for v in V:r^=v
 return r
def insert(x,B):
 while x:
  z=x.bit_length()-1
  if z not in B:B[z]=x;return True
  x^=B[z]
 return False
def rank(V):
 B={}
 for v in V:insert(v,B)
 return len(B)
def compress(V):
 B={};Z=[]
 for x in V:
  c=0
  while x:
   z=x.bit_length()-1
   if z not in B:
    w=1<<len(B);B[z]=x,w;c^=w;break
   u,v=B[z];x^=u;c^=v
  Z.append(c)
 return len(B),Z
dim,Z=zip(*(compress([bt(O[k][q])for q in I])for k in 'uvw'));T=list(zip(*Z))
out=[];t0=time.monotonic()
for ax in [0,1,2]:
 i,j=[x for x in range(3)if x!=ax];n=dim[ax]
 def mm(w):
  B=[0]*dim[i]
  for x in T:
   if not (x[ax]&w).bit_count()%2:continue
   for u in bits(x[i]):B[u]^=x[j]
  return B
 M=[None]+[mm(y)for y in range(1,1<<n)]
 R=[0]+[rank(x)for x in M[1:]]
 A=[i for i in range(1,1<<n)if R[i]==1];Q=[i for i in range(1,1<<n)if R[i]<=2]
 Q0=set(Q);rq=rank(Q);ra=rank(A);C=[mask(j for j,x in enumerate(Q)if j>i and x^y in Q0)for i,y in enumerate(Q)]
 nodes=0;best=[];end=False;maximal=collections.Counter();bestk={}
 def rec(P,B,L):
  global nodes,best,end
  if nodes>=a.budget or time.monotonic()-t0>=a.seconds:end=True;return
  nodes+=1
  if len(L)>len(best):best=L.copy()
  k=len(L)
  if k not in bestk:bestk[k]=L.copy()
  if not P:maximal[k]+=1
  while P:
   if len(L)+P.bit_count()<=len(best):return
   v=P&-P;P^=v;i=v.bit_length()-1;q=Q[i]
   N=B.copy()
   if insert(q,N):rec(P&C[i],N,L+[q])
   if end:return
 rec((1<<len(Q))-1,{},[])
 caps={r:{'components':r-n,'cap':ra+((1<<(r-n))-1)*(len(best)+1)} for r in range(n,14)}
 print(ax,n,'ranks',dict(collections.Counter(R)),'rank1 span',ra,'rank<=2 span',rq,'independent clique',len(best),best,'nodes',nodes,'complete',not end,'caps',caps,flush=True)
 out.append(dict(axis=ax,dimension=n,rank_distribution=dict(collections.Counter(R)),rank1=A,rank1_span=ra,
    rankle2=Q,rankle2_span=rq,independent_clique=best,complete=not end,nodes=nodes,caps=caps))
with open('FMM-A786-active-union-low-rank-contraction-code.json','x')as f:json.dump(dict(component=I,dimensions=dim,axes=out),f,indent=2);f.write('\n')
