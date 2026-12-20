"""Exact missing-corner completion after a full helper kernel; constructive paired lift."""
import collections,itertools,json,time
src=open('fmm_a793_three_helper_bridge_lift.py').read().split("out=[];t0=")[0];exec(src)
F=json.load(open('FMM-A821-width5-full-kernel-frontier.json'))
new='FMM-A804-new-crossing-fixed-contact-exact-F2-313.json';T=read(new);ct=collections.Counter(T)
assert not counts-ct
V=tuple(sorted((ct-counts).elements()));assert len(V)==14;seeds.setdefault(V,new)
base_maps=[comp([x[k]for x in base])for k in range(3)]
n0=[len(P)for Z,P in base_maps]
deadline=time.monotonic()+a.seconds
def mod(x,B):
 z=0
 for k,(u,q) in sorted(B.items(),reverse=True):
  if x>>k&1:x^=u;z^=q
 return x,z
def rnk(X):return len(comp(X)[1])
def map_for(k,S):
 Z,P=base_maps[k];R=Z.copy();Q=P.copy()
 for j in S:
  if coords(T0[j][k],R) is None:extend(R,Q,T0[j][k])
 return R,Q
def corners(M,d,g,da,dc):
 rows=[(M>>(dc*i))&((1<<dc)-1)for i in range(da)];cm=(1<<g)-1
 c1=[v>>g for v in rows[d:]]
 U=[x&cm for x in rows[d:]];V=[x>>g for x in rows[:d]]
 S=list(zip(U,c1));t0=next((x for x in S if any(x)),None)
 if t0 is not None:
  if any(t!=t0 and any(t)for t in S):return None
  u1=sum(1<<j for j,t in enumerate(S)if any(t));v0,v1=t0
  if v1:
   if any(x not in (0,v1)for x in V):return None
   return sum(1<<j for j,x in enumerate(V)if x),u1,v0,v1
  if any(V):return None
  return None,u1,v0,0
 else:
  v1=next((v for v in V if v),0)
  if v1:
   if any(v not in (0,v1)for v in V):return None
   return sum(1<<j for j,v in enumerate(V)if v),0,None,v1
  return (None,0,None,0)
def possibilities(F0,d,g):
 u0,u1,v0,v1=F0
 U=range(1 if not u1 else 0,1<<d)if u0 is None else (u0,)
 V=range(1 if not v1 else 0,1<<g)if v0 is None else (v0,)
 return itertools.product(U,V)
out=[];found=None
for H0 in F['result']['open']:
 S=H0['helpers'];R=[T0[i]for i in S]
 for W in H0['profiles']:
  if not any(len(K)==32 for K in W['kernels_survive']):continue
  if time.monotonic()>deadline:break
  b=W['axis_sacrifice'];a0,c=[i for i in range(3)if i!=b];axes=(a0,b,c)
  d,e,g=[n0[k]for k in axes]
  M=[map_for(k,S)for k in axes];da,db,dc=[len(P)for Z,P in M];assert db==e+4
  def cs(t):return tuple(coords(t[k],Z)for k,(Z,_) in zip(axes,M))
  H=list(map(cs,R))
  # Full kernel is achievable iff all five helpers lie in a 4D complementary B space.
  assert all(not(v&((1<<e)-1))for u,v,w in H)
  X=[xr(pair(u,w,dc)for u,v,w in H if (v>>e & q).bit_count()%2)for q in range(16)]
  C0=[None]+[corners(x,d,g,da,dc)for x in X[1:]]
  Q=[i for i,v in enumerate(C0)if v is not None]
  N0=rnk(Q);close=N0<4
  W0=dict(helpers=S,mode=b,all_kernels=len(W['kernels_survive']),outside_eligible=Q,eligible_rank=N0,
   eliminated_full_kernel=close,witness=None,seed_attempts=0)
  if not close:
   oldM=[sum(((x>>(dc*i))&((1<<g)-1))<<(g*i)for i in range(d))for x in X]
   for L0,f in seeds.items():
    if time.monotonic()>deadline:break
    T=[cs(t)for t in L0];W0['seed_attempts']+=1
    B0,P0=comp([pair(u,w,g)for u,v,w in T]);assert len(P0)==14
    hit=[]
    for q in Q:
     u0,u1,v0,v1=C0[q]
     if u0 is None and v0 is None:
      # No outside restriction on the added dyad, so enumerate all possible corrections.
      # This case is rare; don't turn an unfinished nonclosure into an exclusion.
      if time.monotonic()>deadline:break
     for u,v in possibilities(C0[q],d,g):
      j=coords(oldM[q]^pair(u,v,g),B0)
      if j is not None:
       if rnk([q]+[z for z,i,x,y in hit])>len(hit):
        hit.append((q,j,u^(u1<<d),v^(v1<<g)))
       break
     if len(hit)==4:break
    if len(hit)<4:continue
    ev=lambda x:sum(((x&q).bit_count()%2)<<j for j,(q,k,u,v) in enumerate(hit))
    inv={ev(x):x for x in range(16)};assert len(inv)==16
    V=[(u,v^(inv[sum(1<<j for j,(_,m,x,y) in enumerate(hit)if m>>i&1)]<<e),w)for i,(u,v,w) in enumerate(T)]
    V.extend((u,inv[1<<i]<<e,w)for i,(_,m,u,w) in enumerate(hit))
    result=[t for i,t in enumerate(T0)if i not in IS and i not in S]
    for w in V:
     t=[0]*3
     for k,x,(_,P) in zip(axes,w,M):t[k]=xr(P[i]for i in bits(x))
     result.append(tuple(t))
    verify(result);assert len(result)==312
    found='FMM-A822-exact-binary-rank312-779.json'
    with open(found,'x')as file:
     O=json.load(open(N))
     json.dump(dict(n=O['n'],m=len(result),**{s:[[int(w[k]>>j&1)for j in range(D[k])]for w in result]
           for k,s in enumerate('uvw')}),file,separators=(',',':'));file.write('\n')
    W0['witness']=dict(seed=f,path=found,hit=hit);break
  print(S,b,'outside rank',N0,'of 4','complete case',W0['all_kernels']==1 and close,'positive',found,flush=True)
  out.append(W0)
  if found:break
 if found or time.monotonic()>deadline:break
with open('FMM-A822-pure-exterior-rankone-corner.json','x')as f:
 json.dump(dict(full_rank312=found,profiles=out),f,indent=2);f.write('\n')
