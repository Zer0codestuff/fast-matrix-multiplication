"""Rank-one outside basis condition with modal support enlarged only by active helper images."""
import collections,itertools,json,sys
s=open('fmm_a823_collective_sector_retractions.py').read().split('out=collections.defaultdict(list);t0=')[0];exec(s)
F=json.load(open('FMM-A823-collective-sector-retractions.json'))['result']['open']
F0=json.load(open('FMM-A821-width5-full-kernel-frontier.json'))['result']['open']
W0={tuple(x['helpers']):x for x in F0}
def comp(V):
 B0={};P=[]
 for X in V:
  x,h=X,0
  while x:
   k=x.bit_length()-1
   if k not in B0:B0[k]=x,h^(1<<len(P));P.append(X);break
   v,z=B0[k];x^=v;h^=z
 return B0,P
def cv(x,B):
 h=0
 while x:
  k=x.bit_length()-1
  if k not in B:return None
  v,z=B[k];x^=v;h^=z
 return h
def rnk(X):return len(basis(X))
def outside_rank1(x,d,g,da,dc):
 rows=[(x>>(dc*i))&((1<<dc)-1)for i in range(da)];cm=(1<<g)-1
 V=[w>>g for w in rows[:d]]
 Q=[w for w in rows[d:]if w]
 if not Q:return rnk(V)<=1
 if len(set(Q))!=1:return False
 r=Q[0]>>g
 return all(w in (0,r)for w in V)
def cert(S,b,E):
 h=len(S)
 a,c=[k for k in range(3)if k!=b]
 Z=[j for j in bits(E)]
 # Ensure the projected rank-14 tensor still retracts back onto the full old packet.
 feasible=False
 for m in range(1<<len(Z)):
  X=[A[a][S[j]]for k,j in enumerate(Z)if m>>k&1]
  Y=[A[c][S[j]]for k,j in enumerate(Z)if not(m>>k&1)]
  if miss(X,a) and miss(Y,c):feasible=True;break
 if not feasible:return dict(tested=False,reason='no_termwise_ground_retraction')
 D0={}
 for k in (a,c):
  B1,P1=comp([A[k][j]for j in I]+[A[k][S[j]]for j in Z])
  B2,P2=comp(P1+[A[k][j]for j in S])
  assert P2[:len(P1)]==P1
  D0[k]=len(P1),len(P2),[cv(A[k][j],B2)for j in S]
 d,da,V=D0[a];g,dc,W=D0[c]
 R,RR=comp([C[b][j]for j in S]);U=[cv(C[b][j],R)for j in S];assert len(RR)==h-1
 L=[dyad(v,w,dc)for v,w in zip(V,W)]
 Q=[]
 for t in range(1,1<<(h-1)):
  x=xr(v for v,u in zip(L,U)if (t&u).bit_count()%2)
  if outside_rank1(x,d,g,da,dc):Q.append(t)
 return dict(tested=True,compatible=rnk(Q)>=h-1,rank=rnk(Q),outside_directions=Q,
             mode_bases=[d,da,g,dc],active=Z)
out=collections.defaultdict(list);stats=collections.Counter();cache={}
for D1 in F:
 S=D1['helpers'];Q=[];done=False
 for W in D1['profiles']:
  b=W['mode'];Surv=[];Cert=[]
  for K in W['kept']:
   E=sum(1<<j for j in range(len(S))if (1<<j)not in K)
   k=(tuple(S),b,E)
   if k not in cache:cache[k]=cert(S,b,E)
   C0=cache[k]
   stats[C0.get('tested'),C0.get('compatible')]+=1
   if C0['tested'] and not C0['compatible']:Cert.append([K,C0])
   else:Surv.append(K)
  Q.append(dict(mode=b,kept=Surv,eliminated=Cert))
  if not Surv:done=True;break
 out['closed'if done else 'open'].append(dict(helpers=S,profiles=Q))
print('corner kernel stats',dict(stats),'sets closed',len(out['closed']),'remaining',len(out['open']),flush=True)
for C in out['closed'][:20]:print('closed',C['helpers'],[(q['mode'],len(q['eliminated']))for q in C['profiles']],flush=True)
for C in sorted(out['open'],key=lambda x:min((len(q['kept'])for q in x['profiles']),default=999))[:10]:
 print('open',C['helpers'],[(q['mode'],len(q['kept']),sorted({len(k)for k in q['kept']}))for q in C['profiles']],flush=True)
with open('FMM-A824-kernel-support-corner.json','x')as f:
 json.dump(dict(packet=I,result=out),f,separators=(',',':'));f.write('\n')
