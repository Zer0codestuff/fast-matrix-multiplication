"""Constructive 17->16 bridge search, lifting known rank-14 seeds of the active tensor."""
import argparse,collections,itertools,json,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=50);a=p.parse_args()
N='FMM-A675-native-signed-aligned-full-313-exact.json'
C=json.load(open('FMM-A787-unrestricted-active-14-rank.json'));I=C['component'];IS=set(I)
D=[49,63,63]
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def xr(V):
 r=0
 for v in V:r^=v
 return r
def read(f):
 W=json.load(open(f));return list(zip(*(tuple(sum((c&1)<<j for j,c in enumerate(v))for v in W[k])for k in 'uvw')))
def comp(V):
 B={};P=[]
 for X in V:
  x,h=X,0
  while x:
   k=x.bit_length()-1
   if k not in B:B[k]=x,h^(1<<len(P));P.append(X);break
   v,z=B[k];x^=v;h^=z
 return B,P
def extend(B,P,X):
 x,h=X,0
 while x:
  k=x.bit_length()-1
  if k not in B:B[k]=x,h^(1<<len(P));P.append(X);return
  v,z=B[k];x^=v;h^=z
 raise ValueError('not independent')
def coords(x,B):
 h=0
 while x:
  k=x.bit_length()-1
  if k not in B:return None
  v,z=B[k];x^=v;h^=z
 return h
def pair(u,v,d):
 return sum(v<<(d*i)for i in bits(u))
def xorlist(W):
 K=[0]
 for x in W:K+=list(v^x for v in K)
 return K
def fac(m,e):
 W=(1<<e)-1;c=0;u=0;j=0
 while m:
  x=m&W;m>>=e
  if x:
   if not c:c=x
   elif c!=x:return None
   u|=1<<j
  j+=1
 return (u,c)
def verify(T):
 M=[[0]*D[1]for _ in range(D[0])]
 for u,v,w in T:
  assert u and v and w
  for i,j in itertools.product(bits(u),bits(v)):M[i][j]^=w
 assert all(M[7*i+k][9*l+j]==((1<<(7*j+i))if k==l else 0)
     for i,k,l,j in itertools.product(range(7),range(7),range(7),range(9)))
T0=read(N);base=[T0[i]for i in I];F0=[v for i,v in enumerate(T0)if i not in IS];counts=collections.Counter(F0)
seeds={tuple(sorted(base)):N}
for f in sorted(Path('.').glob('FMM-A781-rank-preserving-active-escape-free0-depth*-seed*.json')):
 T=read(f);q=collections.Counter(T)
 if counts-q:continue
 W=tuple(sorted((q-counts).elements()))
 if len(W)==14:seeds.setdefault(W,str(f))
print('exact physical packet seeds',len(seeds),flush=True)
cases=[((0,1,2),(113,172,180)),((1,2,0),(170,181,188))]
out=[];t0=time.monotonic();found=None;complete=True
for axes,H in cases:
 R=[T0[h]for h in H]; maps=[comp([x[k]for x in base])for k in axes]
 B=[len(P)for Z,P in maps];d,e,g=B
 for t,idx in enumerate([[2],[1,2],[1,0]]):
  Z,P=maps[t]
  for i in idx:extend(Z,P,R[i][axes[t]])
 def cs(t):return tuple(coords(t[k],Z)for k,(Z,_) in zip(axes,maps))
 H0=list(map(cs,R))
 aa,bb=H0[0][0],H0[0][1]^(1<<e);dd=H0[1][0]^(1<<d);cc=H0[2][2]^(2<<g)
 X=1<<d;Y=1<<e;Z=2<<e;SS=1<<g;TT=2<<g
 assert H0==[(aa,Y^bb,TT),(X^dd,Y,SS),(X,Z,TT^cc)]
 assert all(0<u<1<<b for b,u in [(d,aa),(d,dd),(e,bb),(g,cc)])
 Q0=collections.Counter();details=[]
 L=[pair(aa,TT,g+2)^pair(X^dd,SS,g+2),pair(X,TT^cc,g+2)]
 for W0,f in seeds.items():
  if time.monotonic()-t0>=a.seconds:complete=False;break
  W=list(map(cs,W0));assert all(all(x is not None and 0<x<1<<b for x,b in zip(w,B))for w in W)
  UV=[pair(u,v,e)for u,v,w in W];VW=[pair(v,w,g)for u,v,w in W]
  BN,PN=comp(UV);CN,QN=comp(VW);assert PN==UV and QN==VW
  P0=[];Q1=[]
  for p0 in range(1<<e):
   S0=coords(pair(dd,p0,e),BN);T1=coords(pair(aa,p0^bb,e),BN)
   if S0 is not None and T1 is not None:P0.append((p0,S0,T1))
   A0=coords(pair(p0,cc,g),CN)
   if A0 is not None:Q1.append((p0,A0))
  Q0['seeds']+=1;Q0['admissible_p']+=len(P0);Q0['admissible_q']+=len(Q1);Q0['cartesian']+=len(P0)*len(Q1)
  for p0,S0,T1 in P0:
   for q0,A0 in Q1:
    V0=[v for u,v,w in W]
    if xr(V0[i]for i in bits(A0&S0))!=p0 or xr(V0[i]for i in bits(A0&T1))!=q0:continue
    Q0['coupled_inside']+=1
    U0=[u^(X if A0>>i&1 else 0)for i,(u,v,w) in enumerate(W)]
    C0=[w^(SS if S0>>i&1 else 0)^(TT if T1>>i&1 else 0)for i,(u,v,w) in enumerate(W)]
    M=xorlist([pair(u,w,g+2)for u,w in zip(U0,C0)])
    Hit=[]
    for ii,R0 in enumerate([L[0],L[1],L[0]^L[1]],1):
     hit=None
     for i,K in enumerate(M):
      V=fac(R0^K,g+2)
      if V and all(V):hit=(ii,i,V);break
     if hit:Hit.append(hit)
    Q0['outside_fibre_hits']+=len(Hit)
    details.append(dict(seed=f,p=p0,q=q0,first_lift=A0,c1=S0,c2=T1,successful_outside_cosets=[i for i,*_ in Hit]))
    if len(Hit)<2:continue
    V=Hit[:2];J0=[0,0]
    for (i,u,_),(k,v,_) in [V]:
     for j in range(2):
      J0[j]=(u if i>>j&1 else 0)^(v if k>>j&1 else 0)
    W1=[(u,v^(Y if J0[0]>>i&1 else 0)^(Z if J0[1]>>i&1 else 0),w)
        for i,(u,v,w) in enumerate(zip(U0,V0,C0))]
    W1.extend((u,(Y if i&1 else 0)^(Z if i&2 else 0),w)for i,_,(u,w) in V)
    # Return from lifted Y',Z' coordinates to original physical basis Y,Z.
    W1=[(u,v^(p0 if v&Y else 0)^(q0 if v&Z else 0),w)for u,v,w in W1]
    result=[t for i,t in enumerate(T0)if i not in IS and i not in H]
    for w in W1:
     v=[0]*3
     for k,x,(_,P) in zip(axes,w,maps):v[k]=xr(P[i]for i in bits(x))
     result.append(tuple(v))
    verify(result);assert len(result)==312
    found='FMM-A793-779-full-exact-F2-rank312.json'
    O=json.load(open(N))
    with open(found,'x')as ff:
     json.dump(dict(n=O['n'],m=len(result),**{s:[[int(w[k]>>j&1)for j in range(D[k])]for w in result]
           for k,s in enumerate('uvw')}),ff,separators=(',',':'));ff.write('\n')
    break
   if found:break
  if found:break
 print('helpers',H,'compact',B,'counts',dict(Q0),'found',found,flush=True)
 out.append(dict(helpers=H,axis_order=axes,intrinsic_dims=B,stats=Q0,details=details,found=found))
 if found or not complete:break
with open('FMM-A793-three-helper-bridge-lift.json','x')as f:
 json.dump(dict(seeds=len(seeds),completed=complete,result=out,full_rank312=found),f,indent=2);f.write('\n')
