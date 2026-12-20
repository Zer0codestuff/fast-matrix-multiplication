"""Constructive 18->17 reverse substitution, allowing coupled ground shifts and free lifts."""
import argparse,collections,itertools,json,random,time
from pathlib import Path
src=open('fmm_a793_three_helper_bridge_lift.py').read().split("out=[];t0=")[0]
exec(src)
assert a.seconds>0
K=json.load(open('FMM-A799-unpeelable-small-helpers-and-contacts.json'))
G=set(tuple(x)for x in json.load(open('FMM-A805-zero-sector-rigidity.json'))['closed']['4'])|set(tuple(x)for x in json.load(open('FMM-A802-four-helper-fixed-contact-closed.json'))['closed'])
QH=[tuple(S)for S,C in K['results']['4']['open'] if tuple(S)not in G]
new='FMM-A804-new-crossing-fixed-contact-exact-F2-313.json'
T=read(new);ct=collections.Counter(T);assert not counts-ct
V=tuple(sorted((ct-counts).elements()));assert len(V)==14;seeds.setdefault(V,new)
base_maps=[comp([x[k]for x in base])for k in range(3)]
n0=[len(P)for Z,P in base_maps]
deadline=time.monotonic()+a.seconds;rng=random.Random(2744201)
def mod(x,B):
 z=0
 for k,(u,q) in sorted(B.items(),reverse=True):
  if x>>k&1:x^=u;z^=q
 return x,z
def rnk(V):
 B={}
 for v in V:
  while v:
   z=v.bit_length()-1
   if z not in B:B[z]=v;break
   v^=B[z]
 return len(B)
def masks_for(k,H):
 S=[mod(T0[h][k],base_maps[k][0])[0]for h in H];r=rnk(S)
 return [tuple(U)for U in itertools.combinations(H,r)if rnk(S[H.index(i)]for i in U)==r]
def map_for(k,J):
 Z,P=base_maps[k];R=Z.copy();Q=P.copy()
 for j in J:extend(R,Q,T0[j][k])
 return R,Q
def shift_solve(H0,RR,e,k):
 eq={}
 # S_i projected before a change of section on B. Rank-one outside grades cancel across helpers.
 bits0=xr(RR) if False else 0
 for x in RR:bits0|=x
 for j in bits(bits0):
  w=xr((v>>e)for (u,v,z),r in zip(H0,RR)if r>>j&1)
  t=xr(v&((1<<e)-1)for (u,v,z),r in zip(H0,RR)if r>>j&1)
  while w:
   i=w.bit_length()-1
   if i not in eq:eq[i]=w,t;break
   s,z=eq[i];w^=s;t^=z
  if not w and t:return None
 f=[i for i in range(k)if i not in eq]
 def solve(A0):
  P=[0]*k
  for i,t in zip(f,A0):P[i]=t
  for i,(w,t) in sorted(eq.items()):P[i]=t^xr(P[j]for j in bits(w^(1<<i)))
  return P
 return f,solve
def compact_terms(W,D0):
 R=[tuple(v)for v in W if all(v)]
 again=True
 while again:
  again=False
  for k in range(3):
   i,j=[x for x in range(3)if x!=k];P=[pair(v[i],v[j],D0[j])for v in R]
   B0={}
   for t,p in enumerate(P):
    h=1<<t
    while p:
     z=p.bit_length()-1
     if z not in B0:B0[z]=(p,h);break
     q,g=B0[z];p^=q;h^=g
    if not p:
     f=R[t][k];R1=[]
     for j0,x in enumerate(R):
      if j0==t:continue
      y=list(x)
      if h>>j0&1:y[k]^=f
      if all(y):R1.append(tuple(y))
     R=R1;again=True;break
   if again:break
 return R
def stable_shift_values(e,B0,helpers,f,rankB):
 g=sorted(set([0]+[v for u,v,w in B0]+[(v&((1<<e)-1))for u,v,w in helpers]))
 if not f:return [()]
 L=[tuple([0]*len(f))]
 for i in range(len(f)):
  for x in g:
   if not x:continue
   L.append(tuple(x if j==i else 0 for j in range(len(f))))
 for _ in range(32):
  L.append(tuple(rng.choice(g)for j in f))
 return list(dict.fromkeys(L))
out=[];found=None;t0=time.monotonic()
for S in QH:
 if time.monotonic()>deadline:break
 stats=collections.Counter();details=[]
 cfg=[]
 for b in range(3):
  BEs=masks_for(b,S)
  if not BEs or len(BEs[0])!=3:continue
  # Only choose one B section without loss if all its shifts are tried; here the shift pool is bounded.
  for a0,c in itertools.permutations([i for i in range(3)if i!=b]):
   ax=(a0,b,c)
   for JE,KE in itertools.product(masks_for(a0,S),masks_for(c,S)):
    BE=BEs[0];cfg.append((ax,(JE,BE,KE)))
 rng.shuffle(cfg)
 for ax,J in cfg:
  if time.monotonic()>deadline:break
  A,B,C=ax;d,e,g=[n0[k]for k in ax]
  M=[map_for(k,S0)for k,S0 in zip(ax,J)];da,db,dc=[len(P)for Z,P in M]
  assert db==e+3
  def loc(x):return tuple(coords(x[k],m)for k,(m,p) in zip(ax,M))
  H0=[loc(T0[j])for j in S]
  aM,bM,cM=(1<<d)-1,(1<<e)-1,(1<<g)-1
  X=[pair(u&aM,w&cM,g)for u,v,w in H0]
  SL=[xr(pair(u,w,dc)for u,v,w in H0 if v>>(e+j)&1)for j in range(3)]
  L0=xorlist(SL)
  for W0,f in seeds.items():
   if time.monotonic()>deadline:break
   stats['chart_seeds']+=1
   W=list(map(loc,W0));assert all(all(x is not None for x in v)for v in W)
   ba,pa=comp([pair(u,w,g)for u,v,w in W]);assert len(pa)==len(W)
   R,Q=zip(*(mod(x,ba)for x in X))
   E=shift_solve(H0,R,e,3)
   if E is None:continue
   stats['inside_affine_solvable']+=1
   ff,solve=E
   for zz in stable_shift_values(e,W,H0,ff,3):
    if time.monotonic()>deadline:break
    P=solve(zz);V=[(v&bM)^xr(P[j]for j in bits(v>>e))for u,v,w in H0]
    W1=compact_terms([(u,v^xr(B1 for B1,q in zip(V,Q)if q>>i&1),w)
        for i,(u,v,w) in enumerate(W)],[d,e,g])
    stats['shift_trials']+=1
    n=len(W1)
    if n<14:stats['inner_shorter']+=1
    BC,PC=comp([pair(v,w,g)for u,v,w in W1]);AB,PA=comp([pair(u,v,e)for u,v,w in W1]);assert len(PC)==len(PA)==n
    LA=[coords(xr(pair(v,z&cM,g)for v,(u,w,z) in zip(V,H0)if u>>(d+j)&1),BC)for j in range(da-d)]
    if None in LA:continue
    LC=[coords(xr(pair(u&aM,v,e)for v,(u,w,z) in zip(V,H0)if z>>(g+j)&1),AB)for j in range(dc-g)]
    if None in LC:continue
    stats['one_sector_fit']+=1
    if any(xr(V[t]for t,(u,v,w) in enumerate(H0)if u>>(d+i)&1 and w>>(g+j)&1)
        !=xr(W1[t][1]for t in bits(LA[i]&LC[j]))
        for i,j in itertools.product(range(da-d),range(dc-g))):continue
    stats['joint_sector_fit']+=1
    A1=[u^sum(1<<(d+j)for j,v0 in enumerate(LA)if v0>>i&1)for i,(u,v,w) in enumerate(W1)]
    C1=[w^sum(1<<(g+j)for j,v0 in enumerate(LC)if v0>>i&1)for i,(u,v,w) in enumerate(W1)]
    XX=xorlist([pair(u,w,dc)for u,w in zip(A1,C1)])
    D1={};hits=[]
    for q in range(1,8):
     for i,x in enumerate(XX):
      v=fac(L0[q]^x,dc)
      if v is not None:
       if rnk([q]+[z for z,i,x in hits])>len(hits):hits.append((q,i,v))
       break
     if len(hits)==3:break
    stats['external_rank_hits']+=len(hits)
    details.append(dict(seed=f,axes=ax,gauges=J,shifts=P,rank1_directions=[z for z,i,x in hits]))
    if len(hits)<3:continue
    def evalB(x):return sum(((x&q).bit_count()%2)<<j for j,(q,i,v) in enumerate(hits))
    rmap={evalB(x):x for x in range(8)};assert len(rmap)==8
    Z1=[]
    for i,(u,v,w) in enumerate(W1):
     j=rmap[sum(1<<j for j,(_,m,_) in enumerate(hits)if m>>i&1)]
     Z1.append((A1[i],v^(j<<e)^xr(P[k]for k in bits(j)),C1[i]))
    for k,(q,i,(u,w)) in enumerate(hits):
     if not u and not w:continue
     j=rmap[1<<k];Z1.append((u,(j<<e)^xr(P[t]for t in bits(j)),w))
    result=[v for i,v in enumerate(T0)if i not in IS and i not in S]
    for w in Z1:
     v=[0]*3
     for k,x,(_,j) in zip(ax,w,M):v[k]=xr(j[i]for i in bits(x))
     result.append(tuple(v))
    verify(result);assert len(result)<=312
    found=f'FMM-A806-779-F2-exact-{len(result)}.json'
    O=json.load(open(N))
    with open(found,'x')as file:
     json.dump(dict(n=O['n'],m=len(result),**{s:[[int(w[k]>>j&1)for j in range(D[k])]for w in result]
           for k,s in enumerate('uvw')}),file,separators=(',',':'));file.write('\n')
    break
   if found:break
  if found:break
 print(S,'cases',len(cfg),'stats',dict(stats),'exact',found,flush=True)
 out.append(dict(helpers=S,gauges=len(cfg),counts=stats,details=details,verified=found))
 if found:break
with open('FMM-A806-four-helper-reverse-tight-lift.json','x')as f:
 json.dump(dict(seeds=len(seeds),tried=out,full_rank312=found,elapsed=time.monotonic()-t0),f,indent=2);f.write('\n')
