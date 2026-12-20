"""Finite 2-adic ball covering of extra-tangent rank-one fibres."""
import collections,itertools,json,math,time
from fractions import Fraction as Q
s=open('fmm_a866_ghost_raw_dyad_hensel.py').read().split('out=[];t0=')[0];exec(s)
F2=json.load(open(f'FMM-A863-complete-two-adic-fibre-classes-free{a.axis}.json'))
G=json.load(open(f'FMM-A866-ghost-raw-dyad-hensel-free{a.axis}.json'))
G0=json.load(open(f'FMM-A860-raw-span-two-adic-lifts-free{a.axis}.json'))
known=set(NATIVE)
known.update((norm(t['u']),norm(t['v']))for t in G0['exact'])
known.update((norm(t['u']),norm(t['v']))for r in G['branches']for t in r['found'])
KU=collections.defaultdict(set);KV=collections.defaultdict(set);IX=collections.defaultdict(list)
for u,v in sorted(known):
 KU[v].add(u);KV[u].add(v);IX[bitpair(u,4)[0],bitpair(v,4)[0]].append((u,v))
def dirs(V,base,p):
 Q={}
 for v in sorted(V):
  z=tuple(x*base[p]-y*v[p]for x,y in zip(v,base));g=math.gcd(*z)
  if not g:continue
  z=tuple(x//(g&-g)for x in z);w=bitpair(z,4)[0]
  while w:
   k=w.bit_length()-1
   if k not in Q:Q[k]=(w,z);break
   x,y=Q[k];w^=x
 return [z for w,z in Q.values()]
def pivot_rows(A):
 B0={};P=[]
 for j,V in enumerate(zip(*A)):
  x=mask(i for i,v in enumerate(V)if v&1)
  while x:
   k=x.bit_length()-1
   if k not in B0:B0[k]=x;P.append(j);break
   x^=B0[k]
 assert len(P)==len(A)
 return P
def linmod(R,b,m):
 n=len(b);A=[list(x)+[y%m]for x,y in zip(R,b)]
 for i in range(n):
  j=next(j for j in range(i,n)if A[j][i]&1);A[i],A[j]=A[j],A[i]
  c=pow(A[i][i]%m,-1,m);A[i]=[(x*c)%m for x in A[i]]
  for j in range(n):
   if j!=i:
    c=A[j][i];A[j]=[(x-c*y)%m for x,y in zip(A[j],A[i])]
 return [x[-1]for x in A]
def rank_membership(base,P,rr,v,k):
 m=1<<k
 U=[(x-y)%m for x,y in zip(v,base)]
 C=linmod([tuple(x[j]for x in P)for j in rr],[U[j]for j in rr],m)
 if any((u-sum(x[j]*c for x,c in zip(P,C)))%m for j,u in enumerate(U)):return None
 return C
def qraw(y):
 y=y&modmask
 for j,row in PB:
  c=int(y[j])
  if c:y=(y-c*row)&modmask
 return y
out=[];t0=time.monotonic();covers=collections.Counter()
for U in L:
 u,v=int(U['u']),int(U['v']);p0=(u&-u).bit_length()-1;q0=(v&-v).bit_length()-1
 J=[(0,k)for k in range(d)if k!=p0]+[(1,k)for k in range(e)if k!=q0];JJ={x:i for i,x in enumerate(J)}
 X=[rem2(pair(1<<k,v)if q==0 else pair(u,1<<k))for q,k in J];QQ,K=gf2(X);L0=words(K)
 def lift(x,y,t,k):
  X,Y=list(x),list(y)
  for j0 in bits(t):
   h,j=J[j0];[X,Y][h][j]+=1<<k
  return tuple(X),tuple(Y)
 families=[]
 for bu,bv in IX[u,v]:
  for side,D in [(0,dirs(KU[bv],bu,p0)),(1,dirs(KV[bu],bv,q0))]:
   P0=pivot_rows(D)
   M=set(words([mask(JJ[side,k]for k in bits(bitpair(v,4)[0]))for v in D]))
   # Omit a point already covered by a positive-dimensional family.
   if not D and (len(KU[bv])>1 or len(KV[bu])>1):continue
   families.append((bu,bv,side,D,P0,M))
 memo={}
 def close_ball(x,y,k):
  key=x,y,k
  if key in memo:return memo[key]
  m=1<<k
  for i0,(u0,v0,s0,D0,P0,M0)in enumerate(families):
   bu=gx(u0,p0,mod);bv=gx(v0,q0,mod)
   if s0==0:
    if tuple(w%m for w in bv)!=y:continue
    V=rank_membership(bu,D0,P0,x,k)
    if V is None:continue
    bu=tuple((w+sum(t[j]*c for t,c in zip(D0,V)))%mod for j,w in enumerate(bu))
   else:
    if tuple(w%m for w in bu)!=x:continue
    V=rank_membership(bv,D0,P0,y,k)
    if V is None:continue
    bv=tuple((w+sum(t[j]*c for t,c in zip(D0,V)))%mod for j,w in enumerate(bv))
   assert tuple(w%m for w in bu)==x and tuple(w%m for w in bv)==y
   if k==1 and M0!=set(L0):continue
   # Does a normal primitive tangent lift linearly to modulus 2^k?
   S0=[lift((0,)*d,(0,)*e,t,0)for t in L0 if t not in M0]
   for j0 in range(1,k):
    nxt=[]
    for a0,b0 in S0:
     z=qraw(np.multiply.outer(a0,bv).ravel()+np.multiply.outer(bu,b0).ravel())
     assert not np.any(z&((1<<j0)-1))
     rhs=mask(int(t)for t in np.flatnonzero((z>>j0)&1));w0=cover(rhs,QQ)
     if w0 is not None:
      for t in L0:nxt.append(lift(a0,b0,w0^t,j0))
    S0=nxt
    if not S0:break
   if not S0:memo[key]=i0;return i0
  memo[key]=None;return None
 S=[(tuple(int(i in list(bits(u)))for i in range(d)),tuple(int(i in list(bits(v)))for i in range(e)))]
 used=set();log=[];stuck=[]
 for k in range(1,6):
  if not S or time.monotonic()-t0>=a.seconds:break
  N=[];hit=0;dead=0
  for x,y in S:
   z=close_ball(x,y,k)
   if z is not None:used.add(z);hit+=1;continue
   y0=project(x,y);assert not np.any(y0&((1<<k)-1))
   rhs=mask(int(t)for t in np.flatnonzero((y0>>k)&1));w=cover(rhs,QQ)
   if w is None:dead+=1;continue
   for t in L0:N.append(lift(x,y,w^t,k))
  log.append([k,len(S),hit,dead,len(N)]);S=N
  if len(S)>1200:break
 if not S:covers['closed_fibres']+=1
 else:covers['remaining']+=1
 print(a.axis,U['u'],U['v'],'local families',len(families),'cover log',log,'complete',not S,flush=True)
 O0=[dict(base_u=families[z][0],base_v=families[z][1],vary_mode=families[z][2],directions=families[z][3])for z in sorted(used)]
 out.append(dict(u=U['u'],v=U['v'],complete=not S,log=log,families=O0))
 if time.monotonic()-t0>=a.seconds:break
with open(f'FMM-A868-ghost-ball-complete-fibres-free{a.axis}.json','x')as file:
 json.dump(dict(axis=a.axis,branches=out,counts=covers),file,indent=2);file.write('\n')
print('TOTAL',a.axis,dict(covers),'processed',len(out),'/',len(L),flush=True)
