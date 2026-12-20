"""Lift the few excess 2-adic tangent branches and test reconstructed rational dyads exactly."""
import collections,itertools,json,math,time
from fractions import Fraction as Q
s=open('fmm_a860_raw_span_two_adic_lifts.py').read().split('rng=random.Random')[0];exec(s)
F=json.load(open(f'FMM-A865-two-adic-extra-tangent-rejection-free{a.axis}.json'))
L=[U for U in F['branches']if not U['complete'] and U['mod8_ghost_survivors']]
mod=1<<18;modmask=mod-1
raw=[np.multiply.outer(x,y).ravel().astype(np.int64)for x,y in zip(A,B)]
PB={}
for RR in raw:
 y=RR&modmask
 for j0,row in sorted(PB.items(),reverse=True):
  if int(y[j0]):y=(y-int(y[j0])*row)&modmask
 q=np.flatnonzero(y&1);assert q.size
 k=int(q[-1]);PB[k]=(y*pow(int(y[k]),-1,mod))&modmask
assert set(PB)==set(R2)
PB=list(sorted(PB.items(),reverse=True))
def project(u,v):
 y=np.multiply.outer(u,v).ravel().astype(np.int64)&modmask
 for j,row in PB:
  if int(y[j]):y=(y-int(y[j])*row)&modmask
 return y
def gx(v,k,m):
 s=pow(int(v[k]),-1,m)
 return tuple((x*s)%m for x in v)
def recons(V,P,q0):
 C=set()
 for s in range(1,32,2):
  X=tuple(((x*s+P//2)%P)-P//2 for x in V)
  if not any(X)or max(abs(x)for x in X)>min(P//4,128):continue
  C.add(norm(X))
 return sorted(C,key=lambda x:(max(map(abs,x)),sum(map(abs,x)),x))[:6]
def words(V):
 L=[0]
 for x in V:L+=list(y^x for y in L)
 return L
AA=None;M0=None;seen=set();found={}
def exact(u,v):
 global M0
 if (u,v)in seen:return None
 seen.add((u,v))
 if mod3_reduce(outer3(bitpair(u,3),bitpair(v,3)),Q3)!=(0,0):return None
 if M0 is None:M0=flint.fmpq_mat([[int(x[k])for x in raw]for k in piv]).inv()
 V=np.multiply.outer(u,v).ravel().astype(np.int64)
 W=M0*flint.fmpq_mat([[int(V[k])]for k in piv]);C=[Q(str(W[i,0]))for i in range(n)]
 Z=collections.Counter()
 for c,R in zip(C,raw):
  if c:
   for j0 in np.flatnonzero(R):Z[int(j0)]+=c*int(R[j0])
 if {t:v for t,v in Z.items()if v}!={int(t):int(V[t])for t in np.flatnonzero(V)}:return None
 found[u,v]=C;return C
out=[];t0=time.monotonic()
for U in L:
 u,v=int(U['u']),int(U['v']);p0=(u&-u).bit_length()-1;q0=(v&-v).bit_length()-1
 J=[(0,k)for k in range(d)if k!=p0]+[(1,k)for k in range(e)if k!=q0]
 X=[rem2(pair(1<<k,v)if q==0 else pair(u,1<<k))for q,k in J]
 QQ,K=gf2(X);L0=words(K)
 def lift(x,y,t,k):
  X,Y=list(x),list(y)
  for j0 in bits(t):
   h,j=J[j0];[X,Y][h][j]+=1<<k
  return tuple(z% (1<<(k+1))for z in X),tuple(z%(1<<(k+1))for z in Y)
 bu=gx(U['u_basis'][0],p0,4);bv=gx(U['v_basis'][0],q0,4)
 S=[lift(bu,bv,int(j0),1)for j0 in U['mod8_ghost_survivors']];log=[];cand=[]
 for k in range(2,13):
  if time.monotonic()-t0>=a.seconds:break
  log.append([k,len(S)])
  if not S or len(S)>800:break
  if k>=5:
   for x,y in S:
    for U1,V1 in itertools.product(recons(x,1<<k,p0),recons(y,1<<k,q0)):
     C=exact(U1,V1)
     if C is not None and (U1,V1)not in NATIVE:
      cand.append(dict(u=U1,v=V1,coords=list(map(str,C)),level=k))
   if cand:break
  F0=set()
  for x,y in S:
   R=project(x,y);assert not np.any(R&((1<<k)-1))
   rhs=mask(int(t)for t in np.flatnonzero((R>>k)&1))
   z=cover(rhs,QQ)
   if z is not None:
    for t in L0:F0.add(lift(x,y,z^t,k))
  S=sorted(F0)
 print(a.axis,U['u'],U['v'],'level populations',log,'exact ghost points',len(cand),flush=True)
 out.append(dict(u=U['u'],v=U['v'],levels=log,found=cand,excluded=bool(log and log[-1][1]==0)))
 if time.monotonic()-t0>=a.seconds:break
with open(f'FMM-A866-ghost-raw-dyad-hensel-free{a.axis}.json','x')as file:
 json.dump(dict(axis=a.axis,branches=out,exact_new_ghost=len(found),total=len(L)),file,indent=2);file.write('\n')
print('TOTAL',a.axis,'ghost instances',len(out),'exact rational points',len(found),'excluded',sum(x['excluded']for x in out),flush=True)
