"""Full unpeelable five-helper frontier, with batch/zero-sector/kernel certificates."""
import collections,itertools,json,sys
s=open('fmm_a817_joint_sector_kernel_rigidity.py').read().split('V=collections.defaultdict(list);Z=collections.defaultdict(list)')[0];exec(s)
S0=[tuple(map(int,s.split()))for s in open('FMM-A820-width5-unpeelable-complete-summary.log').read().splitlines()[1:] if s.strip()]
assert len(S0)==409 and len(set(S0))==409
z0=json.load(open('FMM-A805-zero-sector-rigidity.json'));known={tuple(t)for t in z0['closed']['5']}
def zero_simple(S):
 h=len(S)
 for b in range(3):
  BQ=basis(C[b][j]for j in S)
  if len(BQ)!=h-1:continue
  for a in range(3):
   if a==b:continue
   c=3-a-b
   VC=[A[c][j]for j in S];WC=[C[c][j]for j in S]
   if len(basis(VC))!=len(basis(WC)):continue
   XY=[dyad(C[a][j],A[c][j],D[c])for j in S]
   Z=[A[b][j]^C[b][j]for j in S]
   E=basis(xr(XY[i]for i,j in enumerate(S)if C[b][j]>>t&1)for t in range(D[b]))
   r=next((k for k in range(D[b]) if R(xr(x for x,v in zip(XY,Z)if v>>k&1),E)),None)
   if r is not None:return [b,a,c,r]
 return None
out=collections.defaultdict(list)
for S in S0:
 a=lift(S)
 if a is not None:
  out['batch'].append([S,a]);continue
 b=zero_simple(S)
 if b is not None:
  out['zero_sector'].append([S,b]);continue
 c,z=detect(S)
 out['kernel_closed'if c else 'open'].append(dict(helpers=S,profiles=z))
print('exact scopes',[(k,len(v))for k,v in out.items()],flush=True)
dist=collections.Counter()
for Z in out['open']:
 n=[len(p['kernels_survive'])for p in Z['profiles']]
 m=[sum(len(K)==32 for K in p['kernels_survive'])for p in Z['profiles']]
 dist[(tuple(n),tuple(m))]+=1
print('unclosed profiles (surviving, full) by mode',sorted(dist.items()),flush=True)
for C in sorted(out['open'],key=lambda x:min((len(q['kernels_survive'])for q in x['profiles']),default=999))[:20]:
 print(C['helpers'],[(q['axis_sacrifice'],len(q['kernels_survive']),q['kernels_survive'][:2])for q in C['profiles']],flush=True)
with open('FMM-A821-width5-full-kernel-frontier.json','x')as f:
 json.dump(dict(packet=I,result=out),f,separators=(',',':'));f.write('\n')
