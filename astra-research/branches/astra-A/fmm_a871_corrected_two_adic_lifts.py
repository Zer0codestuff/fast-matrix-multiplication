"""Odd-pivot 2-adic lifting of rank-one points in the full native paired span."""
import argparse,collections,itertools,json,math,random,time
from pathlib import Path
import numpy as np
import flint
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=60);p.add_argument('--sample',type=int,default=64);a=p.parse_args()
N='FMM-A675-native-signed-aligned-full-313-exact.json'
O=json.load(open(N));F=json.load(open(f'FMM-A735-full-physical-raw-rankone-axis{a.axis}-min1-seed2.json'));assert F['status']=='unsatisfiable'
D=[49,63,63];i,j=[k for k in range(3)if k!=a.axis];d,e=D[i],D[j];n=313
A,B=tuple(O['uvw'[i]]),tuple(O['uvw'[j]])
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def mask(V):return sum(1<<j for j in V)
def pair(u,v):return sum(v<<(e*p)for p in bits(u))
def bitpair(V,p):
 return (mask(i for i,x in enumerate(V)if x%p==1),
         mask(i for i,x in enumerate(V)if x%p==2)) if p==3 else (
         mask(i for i,x in enumerate(V)if x&1),mask(i for i,x in enumerate(V)if x&2))
def outer4(u,v):
 x,y=u;z,w=v
 return pair(x,z),pair(x,w)^pair(y,z)
def sum4(u,v):
 x,y=u;z,w=v
 return x^z,y^w^(x&z)
def mul4(v,p):
 x,y=v
 if p==0:return 0,0
 if p==1:return x,y
 if p==2:return 0,x
 return x,x^y
def digit4(v,k):return (v[0]>>k&1)+2*(v[1]>>k&1)
def m4(V):
 B0={}
 for x in V:
  for k,v in sorted(B0.items(),reverse=True):
   if (c:=digit4(x,k)):x=sum4(x,mul4(v,(-c)%4))
  assert x[0]
  z=x[0].bit_length()-1;B0[z]=mul4(x,digit4(x,z))
 return tuple(sorted(B0.items(),reverse=True))
R4=m4(outer4(bitpair(u,4),bitpair(v,4))for u,v in zip(A,B))
P=mask(k for k,v in R4);R2={k:v[0]for k,v in R4}
def rem4(v):
 # Existing rows may have EVEN entries above their mod-2 pivot.
 # First remove the odd part, then eliminate the high-bit pivot residues.
 for k,u in R4:
  if v[0]>>k&1:v=sum4(v,mul4(u,3))
 for k,u in R4:
  if v[1]>>k&1:v=sum4(v,mul4(u,2))
 return v
assert all(rem4(outer4(bitpair(u,4),bitpair(v,4)))==(0,0)for u,v in zip(A,B))
def rem2(x):
 Q=x&P
 while Q:
  k=Q.bit_length()-1;x^=R2[k];Q=x&P
 return x
def add3(u,v):
 x,y=u;z,w=v
 x0=~(x|y);y0=~(z|w)
 return (x&y0)|(z&x0)|(y&w),(y&y0)|(w&x0)|(x&z)
def outer3(u,v):
 x,y=u;z,w=v
 return pair(x,z)|pair(y,w),pair(x,w)|pair(y,z)
def mod3_reduce(x,S):
 while (k:=(x[0]|x[1]).bit_length()-1)>=0:
  if k not in S:break
  a,b=S[k]
  x=add3(x,(b,a)if x[0]>>k&1 else (a,b))
 return x
Q3={}
for u,v in zip(A,B):
 x=mod3_reduce(outer3(bitpair(u,3),bitpair(v,3)),Q3)
 k=(x[0]|x[1]).bit_length()-1;assert k>=0
 Q3[k]=x if x[0]>>k&1 else (x[1],x[0])
piv=list(Q3)
def gf2(V):
 B0={};K=[]
 for j,x in enumerate(V):
  y=1<<j
  while x:
   k=x.bit_length()-1
   if k not in B0:B0[k]=(x,y);break
   u,v=B0[k];x^=u;y^=v
  if not x:K.append(y)
 return B0,K
def cover(x,B0):
 y=0
 while x:
  k=x.bit_length()-1
  if k not in B0:return None
  u,v=B0[k];x^=u;y^=v
 return y
def norm(V):
 h=math.gcd(*V)
 if next(x for x in V if x)<0:h=-h
 return tuple(x//h for x in V)
NATIVE={(norm(u),norm(v))for u,v in zip(A,B)}
def signed(l,h,t):
 return tuple(((-1 if h>>i&1 else 1)if l>>i&1 else (2 if h>>i&1 else 0))for i in range(t))
def xr(V):
 x=0
 for v in V:x^=v
 return x
def words(V):
 L=[0]
 for x in V:L+=list(z^x for z in L)
 return L
rng=random.Random(13571+a.axis);t0=time.monotonic();L=[];found={};seen=set();count=collections.Counter()
M0=None;A0=None;complete_atoms=True
for U in F['verified_solutions']:
 if time.monotonic()-t0>=a.seconds:complete_atoms=False;break
 u,v=mask(U['first']),mask(U['second']);t,w=rem4((pair(u,v),0));assert not t
 p0=(u&-u).bit_length()-1;q0=(v&-v).bit_length()-1
 J=[(0,k)for k in range(d)if k!=p0]+[(1,k)for k in range(e)if k!=q0]
 X=[rem2(pair(1<<k,v)if q==0 else pair(u,1<<k))for q,k in J]
 QQ,K=gf2(X);c=cover(w,QQ)
 count['atoms']+=1
 if c is None:
  count['mod4_impossible']+=1;continue
 count['mod4_possible']+=1;count[f'tangent_dim_{len(K)}']+=1
 S0=words(K)if len(K)<=6 else [0,*K,*[xr(z for z in K if rng.getrandbits(1))for _ in range(a.sample)]]
 for z in list(dict.fromkeys(S0))[:max(a.sample,64)]:
  if time.monotonic()-t0>=a.seconds:complete_atoms=False;break
  V1=c^z;h=mask(k for l,k in (J[t]for t in bits(V1))if l==0)
  w1=mask(k for l,k in (J[t]for t in bits(V1))if l==1)
  assert rem4(outer4((u,h),(v,w1)))==(0,0)
  x,y=signed(u,h,d),signed(v,w1,e)
  rr=[(0,i)for i,q in enumerate(x)if q==2]+[(1,i)for i,q in enumerate(y)if q==2]
  E=[0]+[1<<i for i in range(min(8,len(rr)))]
  if len(rr)<=3:E=list(range(1<<len(rr)))
  for zz in E:
   U1,V1=list(x),list(y)
   for t in bits(zz):
    l,k=rr[t];V=(U1,V1)[l];V[k]*=-1
   xx,yy=norm(U1),norm(V1)
   if (xx,yy)in NATIVE or (xx,yy)in seen:continue
   seen.add((xx,yy));count['signed_non_native_trials']+=1
   if mod3_reduce(outer3(bitpair(xx,3),bitpair(yy,3)),Q3)!=(0,0):continue
   count['mod3_survivors']+=1
   if M0 is None:
    A0=[np.multiply.outer(x,y).ravel().astype(np.int64)for x,y in zip(A,B)]
    M0=flint.fmpq_mat([[int(x[k])for x in A0]for k in piv]).inv()
   V=np.multiply.outer(xx,yy).ravel().astype(np.int64)
   W=M0*flint.fmpq_mat([[int(V[k])]for k in piv])
   from fractions import Fraction as Q
   C=[Q(str(W[i,0]))for i in range(n)]
   xx0=collections.Counter()
   for coef,T in zip(C,A0):
    if coef:
     for t in np.flatnonzero(T):xx0[int(t)]+=coef*int(T[t])
   if {t:v for t,v in xx0.items()if v}!={int(t):int(V[t])for t in np.flatnonzero(V)}:
    count['exact_rejected']+=1;continue
   count['exact_new_dyads']+=1
   found[xx,yy]=[str(c)for c in C]
 L.append(dict(u=str(u),v=str(v),lift_dimension=len(K)))
print(a.axis,dict(count),'atoms complete',complete_atoms,'new exact dyads',len(found),flush=True)
with open(f'FMM-A871-corrected-two-adic-lifts-free{a.axis}.json','x')as file:
 json.dump(dict(axis=a.axis,counts=count,complete_atoms=complete_atoms,fibres=L,exact=[dict(u=x,v=y,coords=c)for (x,y),c in found.items()]),file,separators=(',',':'));file.write('\n')
