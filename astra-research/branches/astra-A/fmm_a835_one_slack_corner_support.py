"""One optional extra modal line on each side of the projected paired support."""
import collections,itertools,json,sys,time
s=open('fmm_a823_collective_sector_retractions.py').read().split('out=collections.defaultdict(list);t0=')[0];exec(s)
s=open('fmm_a824_kernel_support_corner.py').read()
exec(s[s.index('def comp('):s.index('def cert(')])
F=json.load(open('FMM-A834-one-slack-collective-kernel.json'))['result']['open']
def all0(V):
 L=[0]
 for x in V:L+=list(y^x for y in L)
 return L
def paired_extension(S,b,E,slack):
 h=len(S);a,c=[k for k in range(3)if k!=b]
 W0={}
 Z=list(bits(E))
 def options(k):
  old=[A[k][j]for j in I]+[A[k][S[i]]for i in Z]
  B0,P0=comp(old);B1,P1=comp(P0+[A[k][j]for j in S]);assert P1[:len(P0)]==P0
  extras=P1[len(P0):]
  return P0,P1,all0(extras)
 da,aa,xa=options(a);dc,cc,xc=options(c)
 BB,PB=comp([C[b][j]for j in S]);r=len(PB);assert r==3 and slack==1,(S,b,r,slack)
 F0=[cv(C[b][j],BB)for j in S]
 maxrank=0;best=None;tests=0
 for u,v in itertools.product(xa,xc):
  UA=da+([u]if u else []);VC=dc+([v]if v else [])
  A0,PA=comp(UA+aa);C0,PC=comp(VC+cc)
  assert PA[:len(UA)]==UA and PC[:len(VC)]==VC
  Q0=[dyad(cv(A[a][j],A0),cv(A[c][j],C0),len(PC))for j in S]
  P=[]
  for t in range(1,1<<r):
   x=xr(v for v,f in zip(Q0,F0)if (t&f).bit_count()%2)
   if outside_rank1(x,len(UA),len(VC),len(PA),len(PC)):P.append(t)
  r0=rnk(P);tests+=1
  if r0>maxrank:maxrank=r0;best=[u,v,P]
  if maxrank>=r:break
 return dict(tested_line_extensions=tests,eligible_rank=maxrank,required=r,best=best,active=Z)
def reach_ground(S,b,K,maps,pre):
 h=len(S);R=du[h][frozenset(K)]
 if not R:return True
 a,c=[k for k in range(3)if k!=b]
 d,da,V=maps[a];e,dc,W=maps[c]
 for s,projW in pre[c]:
  M=load(V,projW,R,h,e)
  if len(basis(M))==len(basis(x>>d for x in M)):return True
 # Different coordinate ordering can expose a section with a smaller first residual.
 d,da,V=maps[c];e,dc,W=maps[a]
 for s,projW in pre[a]:
  M=load(V,projW,R,h,e)
  if len(basis(M))==len(basis(x>>d for x in M)):return True
 return False
out=collections.defaultdict(list);stats=collections.Counter();cache={}
for C1 in F:
 S=C1['helpers'];h=len(S);maps=[coord_map(k,S)for k in range(3)]
 pre=[]
 for d,da,V in maps:
  M=(1<<d)-1;X=all_vectors(v&M for v in V)
  assert len(X)<=1<<(h-(da-d))
  pre.append([(f,[(v&M)^xr(f[k]for k in bits(v>>d))for v in V])for f in itertools.product(X,repeat=da-d)])
 Q=[];done=False
 for P in C1['profiles']:
  b=P['mode'];Surv=[];Cert=[]
  for K in P['survive']:
   if not reach_ground(S,b,K,maps,pre):
    stats['no_ground_retraction']+=1;Surv.append(K);continue
   if P['slack']<0:
    stats['ground_rank_exceeds_retained']+=1
    Cert.append([K,dict(reason='14 exceeds retained 13 after five independent substitutions')])
    continue
   E=sum(1<<j for j in range(h)if (1<<j)not in K)
   k=(tuple(S),b,E)
   if k not in cache:cache[k]=paired_extension(S,b,E,P['slack'])
   X=cache[k]
   o=X['eligible_rank']<X['required'];stats['rejected'if o else 'still_possible']+=1
   if o:Cert.append([K,X])
   else:Surv.append(K)
  Q.append(dict(mode=b,kept=Surv,eliminated=Cert))
  if not Surv:done=True;break
 out['closed'if done else 'open'].append(dict(helpers=S,profiles=Q))
print('one-slack corner counts',dict(stats),'sets closed',len(out['closed']),'remaining',len(out['open']),flush=True)
for C in out['closed']:print('closed',C['helpers'],[(q['mode'],len(q['eliminated']))for q in C['profiles']],flush=True)
for C in sorted(out['open'],key=lambda x:min((len(q['kept'])for q in x['profiles']),default=999))[:10]:
 print('open',C['helpers'],[(q['mode'],len(q['kept']),sorted({len(k)for k in q['kept']}))for q in C['profiles']],flush=True)
with open('FMM-A835-one-slack-corner-support.json','x')as f:
 json.dump(dict(packet=I,result=out,counts=stats),f,separators=(',',':'));f.write('\n')
