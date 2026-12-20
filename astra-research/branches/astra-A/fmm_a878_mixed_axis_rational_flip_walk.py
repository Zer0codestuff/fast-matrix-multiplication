"""Finite two-pole-seeded mixed-axis flip walk, allowing one temporary plus term."""
import argparse,collections,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--visits',type=int,default=3500);p.add_argument('--seed',type=int,default=937978);a=p.parse_args()
rng=random.Random(a.seed)
N='FMM-A675-native-signed-aligned-full-313-exact.json'
truth={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
def norm(V):
 h=math.lcm(*(Q(x).denominator for x in V))
 A=tuple(int(Q(x)*h)for x in V);g=math.gcd(*A)
 if not g:return A,Q(0)
 if next(x for x in A if x)<0:g=-g
 return tuple(x//g for x in A),Q(g,h)
def linear(U,V,t):
 p,q=t.numerator,t.denominator
 A=tuple(q*x+p*y for x,y in zip(U,V));g=math.gcd(*A)
 if not g:return A,Q(0)
 if next(x for x in A if x)<0:g=-g
 return tuple(x//g for x in A),Q(g,q)
def merge(T):
 T=list(T)
 while True:
  seen={};hit=None
  for i,t in enumerate(T):
   for j in range(3):
    r,s=[k for k in range(3)if k!=j]
    k=(j,t[r],t[s])
    if k in seen:hit=(seen[k],i,j);break
    seen[k]=i
   if hit:break
  if hit is None:return tuple(T)
  i,l,j=hit;U=list(T[i]);V=T[l]
  w,c=linear(U[j],V[j],V[3]/U[3]);U[j]=w;U[3]*=c
  T.pop(l)
  if U[3]:T[i]=tuple(U)
  else:T.pop(i)
def load(f):
 O=json.load(open(f));W=[]
 for t in zip(*(O[k]for k in 'uvw')):
  K=[norm(v)for v in t];W.append(tuple([x for x,c in K]+[math.prod(c for x,c in K)]))
 assert all(t[3]for t in W)
 return tuple(W)
def expand(T):
 A=collections.Counter()
 for t in T:
  X=[[(i,x)for i,x in enumerate(v)if x]for v in t[:3]]
  for (i,u),(j,v),(k,w) in itertools.product(*X):A[i,j,k]+=u*v*w*t[3]
 return {k:x for k,x in A.items()if x}
def groups(T):
 G=[collections.defaultdict(list)for _ in range(3)]
 for i,t in enumerate(T):
  for j in range(3):G[j][t[j]].append(i)
 return G
def pairs(T,G,touch=None):
 P=[]
 for k,F in enumerate(G):
  for L in F.values():
   if len(L)<2:continue
   for i,j in itertools.combinations(L,2):
    if touch is None or i in touch or j in touch:P.append((k,i,j))
 return P
def invspan(a,b):
 i=next(i for i,v in enumerate(a)if v)
 j=next((j for j in range(len(a))if a[i]*b[j]!=a[j]*b[i]),None)
 if j is None:return None
 w=a[i]*b[j]-a[j]*b[i]
 return i,j,w
def coeffs(v,a,b,S):
 i,j,w=S;p=v[i]*b[j]-v[j]*b[i];q=a[i]*v[j]-a[j]*v[i]
 if all(w*z==p*x+q*y for z,x,y in zip(v,a,b)):return p,q
cache={}
def hits(a,b,G):
 key=a,b
 if key not in cache:
  R=invspan(a,b);H0=[]
  if R is not None:
   U=[v for v in G if v not in (a,b)]
   for v in U:
    c=coeffs(v,a,b,R)
    if c and all(c):H0.append(Q(c[1],c[0]))
  L=tuple(sorted(set(H0)))
  if len(cache)<50000:cache[key]=L
  return L
 return cache[key]
def move(T,k,i,j,l):
 a,b=[r for r in range(3)if r!=k];u=list(T[i]);v=list(T[j]);assert u[k]==v[k]
 u[a],c=linear(u[a],v[a],l)
 r=-u[3]*l/v[3]
 v[b],d=linear(v[b],u[b],r)
 u[3]*=c;v[3]*=d
 W=list(T)
 for p,t in [(i,u),(j,v)]:W[p]=tuple(t)
 return merge([t for t in W if t[3]])
def split(T,G):
 P=[(i,k)for i,t in enumerate(T)for k in range(3)if any(len(G[j][t[j]])>1 for j in range(3)if j!=k)]
 if not P:return
 i,k=rng.choice(P);a0=list(T[i]);b0=list(T[i])
 V=[v for v,L in G[k].items()if v!=a0[k] and len(L)>=2]
 if not V:return
 v=rng.choice(V);s=rng.choice([Q(-1),Q(1),Q(1,2),Q(2)])
 a0[k],w=linear(a0[k],v,s);a0[3]*=w;b0[k]=v;b0[3]*=-s
 U=list(T);U[i]=tuple(a0);U.append(tuple(b0))
 return tuple(U),{i,len(U)-1}
def tangents(T,G):
 R=[]
 for i,(u,v,w,c0)in enumerate(T):
  for j in G[2][w]:
   if i==j:continue
   a,b,_,_=T[j]
   if a==u or b==v:continue
   for k in G[1][v]:
    if k not in (i,j)and T[k][0]==a and T[k][2]!=w:R.append((i,j,k))
 return R
def dump(T,f):
 O=json.load(open(N))
 V=[[]for _ in range(3)]
 for u,v,w,c in T:
  for i,x in enumerate([u,v,tuple(c*y for y in w)]):V[i].append([str(z)for z in x])
 with open(f,'x')as file:json.dump(dict(n=O['n'],m=len(T),**dict(zip('uvw',V))),file,separators=(',',':'));file.write('\n')
seeds=[N]+[v['path']for v in json.load(open('FMM-A862-even-pivot-rational-seed-exchanges.json'))['seeds']]
M=[(f,load(f))for f in seeds];pool=[(T,-1,[],f)for f,T in M]
known=set(hash(tuple(sorted(T)))for f,T in M)
t0=time.monotonic();N0=0;out=[];stats=collections.Counter();best=0;found=None;tangent_seed=[]
while pool and N0<a.visits and time.monotonic()-t0<a.seconds:
 ip=rng.randrange(len(pool));T,last,trace,f=pool[ip];G=groups(T)
 if len(T)==313 and rng.random()<.13:
  a0=split(T,G)
  if a0:
   U,touch=a0;S=groups(U);L=pairs(U,S,touch);N1=len(U)
   if L:T,G=U,S
   else:L=pairs(T,G)
  else:L=pairs(T,G)
 else:L=pairs(T,G)
 if not L:
  pool.pop(ip);continue
 X=[v for v in L if v[0]!=last];L=X or L
 C=rng.sample(L,min(3,len(L)))
 for k,i,j in C:
  if rng.random()<.5:i,j=j,i
  u,v=[l for l in range(3)if l!=k]
  U=T[i];V=T[j];s=U[3]/V[3]
  H=list(hits(U[u],V[u],G[u]))+[-x/s for x in hits(V[v],U[v],G[v])]
  H.extend(rng.sample([Q(1),Q(-1),Q(2),Q(-2),Q(1,2),Q(-1,2)],2))
  for l in rng.sample(list(set(H)),min(3,len(set(H)))):
   if l.numerator.bit_length()>30 or l.denominator.bit_length()>30:continue
   W=move(T,k,i,j,l);N0+=1
   if len(W)<=312:
    assert expand(W)==truth
    found=f'FMM-A878-rational-exact-779-rank{len(W)}.json';dump(W,found)
    print('VERIFIED',found,f,trace,[k,i,j,str(l)],flush=True);break
   S=hash(tuple(sorted(W)))
   if S in known:continue
   known.add(S);stats[len(W)]+=1
   G0=groups(W);p0=sum(len(v)*(len(v)-1)//2 for h in G0 for v in h.values())
   U0=tangents(W,G0)
   if U0 and len(W)==313 and len(tangent_seed)<12:
    fp=f'FMM-A878-rational-tangent-triple-seed{len(tangent_seed)}.json'
    assert expand(W)==truth;dump(W,fp)
    tangent_seed.append(dict(path=fp,triangles=U0,source=f,trace=trace+[[k,i,j,str(l)]]))
    print('new exact rational tangent-seed',fp,U0[:6],flush=True)
   if p0>best:
    best=p0;out.append(dict(score=p0,source=f,trace=trace+[[k,i,j,str(l)]]))
   if len(trace)<12 and (len(pool)<180 or rng.random()<.3):
    pool.append((W,k,trace+[[k,i,j,str(l)]],f))
    if len(pool)>250:pool.pop(rng.randrange(len(M),len(pool)))
  if found:break
 if found:break
print('visited moves',N0,'unique states',dict(stats),'tangent seeds',len(tangent_seed),'best common-factor score',best,'witness',found,flush=True)
with open('FMM-A878-mixed-axis-rational-flip-walk.json','x')as file:
 json.dump(dict(seeds=seeds,visit_count=N0,new=stats,tangent_seeds=tangent_seed,full_rank312=found,score_records=out),file,indent=2);file.write('\n')
