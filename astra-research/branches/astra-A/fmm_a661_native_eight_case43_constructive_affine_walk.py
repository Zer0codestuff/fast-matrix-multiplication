"""Bounded exact color-kernel walk, plus raw uncompressed lift on every candidate <=31."""
import json,time,random,itertools,collections
from collections import defaultdict, Counter
from fmm_a656_native_eight_near_tight_small_grade_closure import C,T0,makemacro,profiles,kword,tword,add,rem,rank,xi,xsum,basis,kernel
from fmm_a658_native_eight_exact_two_kernel_colored_rank import constraints,affine,annihilator

i=43; x=C[i];I=x['rep'];Q0=x['certificate']; d,_,M=makemacro(T0,I);d=[4*d[0],3*d[1],4*d[2]]
j=Q0['axis'];a,b=[i for i in range(3)if i!=j];F=Q0['projection'];s=31*Q0['scale']-Q0['matrix_rank']
def cut(v):return sum(((v&w).bit_count()%2)<<j for j,w in enumerate(F))
H=[(v[a],cut(v[j]),v[b])for v in M];di,dj,p,R0=d[a],d[b],Q0['exterior'],Q0['matrix_rank']
A={g:D for g,D in profiles(H,di,dj,p,R0,s,time.monotonic()+80)[0]}
FAR=tuple()
B={g:D for g,D in profiles([(y,h,x)for x,h,y in H],dj,di,3-p,R0,s,time.monotonic()+80)[0]}
W0=json.load(open('FMM-A657-native-eight-projected-color-rank-cuts.json'))
def solve(B,u):
 q=0
 while u:
  j=u.bit_length()-1
  if j not in B:return None
  z,w=B[j];u^=z;q^=w
 return q
def span(G):
 H=[0]
 for x in G:H += [x^u for u in H]
 return H
def outer(u,v,d):
 return sum(u<<(d*j)for j in xi(v))
def certify(P,r,dj,di,raw):
 C=defaultdict(list)
 for (h,y),x in zip(P,r):C[h].append((y,x))
 T=[]
 for h,U in C.items():
  F={}
  for k in range(di):
   q=0
   for y,x in U:
    if x>>k&1:q^=y
   u=add(F,q,1<<k)
  L=[v for v,_ in F.values()]
  G={}
  for l,v in enumerate(L):assert add(G,v,1<<l) is None
  Q=[0]*len(L)
  for k in range(di):
   q=0
   for y,x in U:
    if x>>k&1:q^=y
   f=solve(G,q);assert f is not None
   for l in xi(f):Q[l]|=1<<k
  T.extend((u,h,w)for u,w in zip(Q,L))
 # Verify projected and actual source separately; projected coefficients may exist without raw lift.
 target0=0;z=0
 for u,h,w in H:target0^=tword(u,h,w,di,dj)
 for u,h,w in T:z^=tword(u,h,w,di,dj)
 assert z==target0
 G={}
 for k,(u,h,w)in enumerate(T):add(G,outer(u,w,di),1<<k)
 Coeff=[];no=0
 for k in range(d[j]):
  q=0
  for u,v,w in raw:
   if v>>k&1:q^=outer(u,w,di)
  sol=solve(G,q);no+=sol is None;Coeff.append(sol)
 if no:return dict(projected=T,raw_misses=no)
 X=[(u,sum(((z>>i)&1)<<k for k,z in enumerate(Coeff)),w)for i,(u,h,w)in enumerate(T)]
 # The original compressed weights must agree for a useful exact full-size lift.
 check=[0]*d[j];target=[0]*d[j]
 for u,v,w in X:
  for k in xi(v):check[k]^=outer(u,w,di)
 for u,v,w in raw:
  for k in xi(v):target[k]^=outer(u,w,di)
 assert check==target
 return dict(projected=T,raw=X,raw_misses=0)

rr=random.Random(661);O=[];secs=33
for q in W0:
 if q['case']!=43:continue
 g,h=q['profile'];X=q['solves'][1];P,K,CO=X[4:];Y=A[tuple(g)];Z=B[tuple(h)]
 E,_,init,ok=constraints(P,Y,di,K,CO);assert ok
 par,F0=affine(E,len(K)*di)
 R0=[0]*len(P)
 for k,(b,y)in enumerate(P):
  v=0
  for l,kk in enumerate(K):
   if kk>>k&1:v^=(par>>(di*l))&((1<<di)-1)
  R0[k]=init[k]^v
 I0=defaultdict(list);B0=defaultdict(dict)
 for l,(h,y)in enumerate(P):I0[h].append(l);assert add(B0[h],y,1<<l)is None
 R1=[0]*len(P);native_ok=True
 for x,h,y in H:
  if not h:continue
  C1=solve(B0[h],y)
  if C1 is None:native_ok=False;break
  for k in xi(C1):R1[k]^=x
 Yb={}
 for h,U in Y.items():
  D0={};[add(D0,u)for u in U];Yb[h]=D0
 if native_ok and any(rem(Yb[b],R1[l])for l,(b,y)in enumerate(P)):native_ok=False
 def score(X):return sum(rank([X[i]for i in L])for L in I0.values())
 print('SEED',q['profile'],'particular',score(R0),'native admissible',native_ok,score(R1)if native_ok else None,flush=True)
 t0=time.monotonic();pool={};D1={b:annihilator(U,di)for b,U in Y.items()}
 def reg(k):
  if not k or k in pool:return
  c=tuple(sorted({P[i][0]for i in xi(k)}))
  X=kernel([sum(((a>>j)&1)<<l for l,a in enumerate([a for b in c for a in D1[b]]))for j in range(di)])
  if X:pool[k]=(c,list(xi(k)),X)
 for k in K:reg(k)
 for a,b in itertools.combinations(K,2):
  z=a^b
  if len({P[i][0]for i in xi(z)})<=5:reg(z)
 # Exact minimum-three color circuits from b1+b2=b3; include all physical common lines that give a move.
 U0={b:{y for y in span(U)if y}for b,U in Z.items()}
 for a,b in itertools.combinations(range(1,16),2):
  c=a^b
  if c<=b:continue
  for y in U0[a]&U0[b]&U0[c]:
   reg(solve(B0[a],y)^solve(B0[b],y)^solve(B0[c],y))
 print('MOVES',len(pool),collections.Counter(len(x[0])for x in pool.values()),flush=True)
 seeds=[R0]+([R1]if native_ok else []);best=min(seeds,key=score);bv=score(best);bl=best[:]
 n=0;win=None;movelist=list(pool.values())
 while time.monotonic()-t0<secs and n<600000:
  R=rr.choice(seeds+[bl])[:];r=score(R)
  for k in range(140):
   n+=1
   C,IX,V=rr.choice(movelist)
   K0={b:rank([R[i] for i in I0[b]])for b in C}
   D0={};[add(D0,v)for v in V]
   Y={0}
   for h0 in C:
    F1=basis([R[i]for i in I0[h0]])
    if len(F1)<=7:Y.update(y for y in span(F1)if not rem(D0,y))
   for a in range(3):Y.add(xsum(rr.randint(1,(1<<len(V))-1),V))
   Y.discard(0)
   best0=None
   for y in Y:
    W=R[:]
    for i in IX:W[i]^=y
    t=r+sum(rank([W[i]for i in I0[b]])-K0[b]for b in C)
    if best0 is None or t<best0[0]:best0=(t,W)
   if best0:
    t,W=best0
    if t<=r or rr.random()<0.018:R=W;r=t
   if r<bv:
    bv=r;bl=R[:]
    print('BEST',q['profile'],n,bv,flush=True)
   if r<=31:
    # The original three axes are tracked outside the search above.
    raw=[(v[[m for m in range(3)if m!=j][0]],v[j],v[[m for m in range(3)if m!=j][1]])for v in M]
    D0=certify(P,R,dj,di,raw);win=dict(rank=r,terms=D0)
    if not D0['raw_misses']:break
  if win and not win['terms']['raw_misses']:break
 O.append(dict(case=43,profile=q['profile'],steps=n,min_cost=bv,native_admissible=native_ok,win=win))
 print('DONE',q['profile'],n,bv,win is not None,flush=True)
with open('FMM-A661-native-eight-case43-constructive-affine-walk.json','x')as f:json.dump(O,f,indent=2);f.write('\n')
