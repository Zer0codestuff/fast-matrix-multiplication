"""One-slack sector obstruction; exact kernel restrictions for multi-dimensional projected relations."""
import collections,itertools,json,sys,time
s=open('fmm_a823_collective_sector_retractions.py').read().split('out=collections.defaultdict(list);t0=')[0]
s=s.replace('def test(S,P,K,maps,pre):','def test(S,P,K,maps,pre,slack=0):')
s=s.replace('if K0==K1 and K1<max_rank:', 'if K0==K1 and max_rank-K1>slack:')
exec(s)
F=json.load(open('FMM-A831-many-contacts-atlas-free.json'))['open']
out=collections.defaultdict(list);t0=time.monotonic();counts=collections.Counter()
for P in F:
 S=P['helpers'];h=len(S);assert h==5
 maps=[coord_map(k,S)for k in range(3)]
 pre=[]
 for d,da,V in maps:
  M=(1<<d)-1
  X=all_vectors(v&M for v in V)
  assert len(X)<=1<<(h-(da-d))
  L=[]
  for f in itertools.product(X,repeat=da-d):
   V1=[(v&M)^xr(f[k]for k in bits(v>>d))for v in V];L.append((f,V1))
  assert len(L)<=64;pre.append(L)
 Q=[];done=False
 for b in range(3):
  r=maps[b][1]-maps[b][0];slack=h-1-r
  if slack==0:continue # Already covered by the stronger tight test.
  if slack>=2:continue
  Z=[z for z in range(1<<h)if not xr(C[b][S[j]]for j in bits(z))]
  F0={z for z in Z if not xr(A[b][S[j]]for j in bits(z))}
  KK=[K for K in SP[h]if K.intersection(Z)==F0]
  hit=[];surv=[]
  for K in KK:
   q0=test(S,dict(axis_sacrifice=b),K,maps,pre,slack=slack)
   (hit if q0 else surv).append([sorted(K),q0]if q0 else sorted(K))
  counts['profiles']+=1;counts['kernels']+=len(KK);counts['excluded_kernels']+=len(hit)
  Q.append(dict(mode=b,slack=slack,quotient_relations=Z,fixed_kernel=sorted(F0),
                certificates=hit,survive=surv))
  if not surv:done=True;break
 out['closed'if done else 'open'].append(dict(helpers=S,profiles=Q))
print('with one slack',dict(counts),'closed',len(out['closed']),'open',len(out['open']),flush=True)
for C in out['closed']:print('closed',C['helpers'],[(q['mode'],len(q['certificates']))for q in C['profiles']],flush=True)
for C in sorted(out['open'],key=lambda x:min((len(q['survive'])for q in x['profiles']),default=999))[:12]:
 print('open',C['helpers'],[(q['mode'],len(q['certificates']),len(q['survive']))for q in C['profiles']],flush=True)
with open('FMM-A834-one-slack-collective-kernel.json','x')as f:
 json.dump(dict(packet=I,result=out,counts=counts),f,separators=(',',':'));f.write('\n')
