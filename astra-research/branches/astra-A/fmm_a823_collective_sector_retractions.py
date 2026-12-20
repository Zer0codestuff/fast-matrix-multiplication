"""Simultaneous linear-combination retractions (not termwise killing) for every small quotient kernel."""
import collections,itertools,json,sys,time
s=open('fmm_a817_joint_sector_kernel_rigidity.py').read().split('V=collections.defaultdict(list);Z=collections.defaultdict(list)')[0];exec(s)
F=json.load(open('FMM-A821-width5-full-kernel-frontier.json'))
E0=json.load(open('FMM-A822-pure-exterior-rankone-corner.json'))['profiles']
flag={(tuple(z['helpers']),z['mode'])for z in E0 if z['eliminated_full_kernel']}
closed0={tuple(z['helpers'])for z in E0 if z['eliminated_full_kernel'] and z['all_kernels']==1}
def coord_map(k,S):
 v=[A[k][j]for j in I]+[A[k][j]for j in S]
 B0={};d=0
 for x in v:
  p=0
  while x:
   z=x.bit_length()-1
   if z not in B0:B0[z]=(x,p^(1<<d));d+=1;break
   u,q=B0[z];x^=u;p^=q
 def project(x):
  p=0
  while x:
   z=x.bit_length()-1;u,q=B0[z];x^=u;p^=q
  return p
 return (len(B[k]),d,[project(A[k][j])for j in S])
def all_vectors(V):
 L=[0]
 for x in basis(V).values():L+=list(x^y for y in L)
 return L
def load(A0,C0,R,h,c_dim):
 O=[]
 for s in R:
  for k in range(c_dim):
   O.append(xr(A0[i]for i in bits(s)if C0[i]>>k&1))
 return O
def test(S,P,K,maps,pre):
 h=len(S);b=P['axis_sacrifice'];R=du[h][frozenset(K)]
 if not R:return None
 for a in range(3):
  if a==b:continue
  c=3-a-b
  d,da,V=maps[a];e,dc,W=maps[c]
  V0=load(V,W,R,h,dc)
  max_rank=len(basis(x>>d for x in V0))
  if not max_rank:continue
  for s,projW in pre[c]:
   M=load(V,projW,R,h,e)
   K0=len(basis(M));K1=len(basis(x>>d for x in M))
   if K0==K1 and K1<max_rank:
    return dict(a=a,b=b,c=c,retraction=s,wing_before=max_rank,wing_after=K1)
 return None
out=collections.defaultdict(list);t0=time.monotonic()
for P in F['result']['open']:
 S=P['helpers'];h=len(S)
 if tuple(S)in closed0:continue
 if time.monotonic()-t0>65:break
 maps=[coord_map(k,S)for k in range(3)]
 pre=[]
 for d,da,V in maps:
  M=(1<<d)-1
  X=all_vectors(v&M for v in V)
  assert len(X)<=1<<(h-(da-d))
  L=[]
  for f in itertools.product(X,repeat=da-d):
   V1=[(v&M)^xr(f[k]for k in bits(v>>d))for v in V];L.append((f,V1))
  assert len(L)<=64
  pre.append(L)
 Q=[];done=False
 for W in P['profiles']:
  hit=[];surv=[]
  for K in W['kernels_survive']:
   if len(K)==32 and (tuple(S),W['axis_sacrifice'])in flag:continue
   R=test(S,W,K,maps,pre)
   if R:hit.append([K,R])
   else:surv.append(K)
  Q.append(dict(mode=W['axis_sacrifice'],hit=hit,kept=surv))
  if not surv:done=True;break
 out['closed'if done else 'open'].append(dict(helpers=S,profiles=Q))
print('already fully closed by pure outside',len(closed0),'collective additionally closed',len(out['closed']),
 'open analysed',len(out['open']),'time',time.monotonic()-t0,flush=True)
for C in out['closed'][:18]:print('closed',C['helpers'],[(q['mode'],len(q['hit']))for q in C['profiles']],flush=True)
for C in sorted(out['open'],key=lambda x:min((len(q['kept'])for q in x['profiles']),default=999))[:10]:
 print('open',C['helpers'],[(q['mode'],len(q['kept']),sorted({len(k)for k in q['kept']}))for q in C['profiles']],flush=True)
with open('FMM-A823-collective-sector-retractions.json','x')as f:
 json.dump(dict(packet=I,previously_full_corner_closed=sorted(closed0),result=out,
  complete=len(closed0)+len(out['closed'])+len(out['open'])==len(F['result']['open']),
  elapsed=time.monotonic()-t0),f,separators=(',',':'));f.write('\n')
