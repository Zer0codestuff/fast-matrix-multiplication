"""Use projected exact rank15 algorithms as local starting points for rank10/13 quotient search."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,collections,subprocess,random
from fmm_a543_local_rank15_output_quotient_opportunity import canon,orbits
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal
from fmm_a478_coupled_macro_substitution_closure import compact
from fmm_a519_targeted_three_residual_plus_seam import norm0
from fmm_a492_verified_mixed_bridge_seed_generator import coeff
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('orbits',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=80);p.add_argument('--max-per-type',type=int,default=20);a=p.parse_args();d=json.loads(a.source.read_bytes());H,Rep=orbits(a.orbits);Z=collections.defaultdict(list);S=collections.Counter();rr=random.Random(547)
 def build(T,L,ty):
  E=eliminate(L);r,V=compact([normal(v,E)for u,v,w in T]);Q=norm0([(u,v,w)for (u,_,w),v in zip(T,V)]);n=len(Q);q=10 if len(L)==3 else 13;
  C=[collections.Counter(z[i]for z in Q)for i in range(3)];c=sum(v*(v-1)//2 for c in C for v in c.values());S[ty,n]+=1;return n,-c,rr.random(),dict(terms=Q,plane=L,type=ty,goal=q,output_dim=r,source_recipe=T)
 def mr(x):return rank([x>>j&7 for j in (0,3,6)])
 for T0 in d['solutions']:
  T=[tuple(t)for t in T0['scheme']];V={v for u,v,w in T};
  for b in sorted(V):Z[7+mr(b)].append(build(T,[b],7+mr(b)));
  for L in {canon(t)for t in combinations(V,3)if rank(t)==3}:
   idx=H.get(L);
   if idx is not None:Z[idx].append(build(T,L,idx))
 T=[tuple(t)for t in d['solutions'][0]['scheme']];
 for r in range(7):
  if not Z[r]:Z[r].append(build(T,Rep[r],r))
 R=[];
 for i,L in sorted(Z.items()):
  L.sort(key=lambda z:z[:3]);D=set();t=0
  for n,m,_,q in L:
   u=tuple(q['terms']);
   if u not in D:D.add(u);R.append(q);t+=1
   if t==a.max_per_type:break
 print('seeds',len(R),'by type',collections.Counter((q['type'],len(q['terms']))for q in R),flush=True);
 f=a.out.with_suffix('.txt');
 with f.open('x')as fp:
  print(len(R),file=fp)
  for q in R:
   print(q['goal'],len(q['terms']),file=fp);[print(*z,file=fp)for z in q['terms']]
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a547_output_quotient_rank_search',str(a.seconds),'547','100000'],stdin=fp,capture_output=True,text=True,timeout=a.seconds+8,check=True);
 a.out.with_suffix('.log').open('x').write(r.stdout+r.stderr);L=r.stdout.splitlines();Rs=[];
 for j,l in enumerate(L):
  if not l.startswith(('WIN ','BETTER ')):continue
  kind,r0,n=l.split();r0=int(r0);n=int(n);T=[tuple(map(int,x.split()))for x in L[j+1:j+1+n]];q=R[r0];assert coeff(T,6,q['output_dim'],6)==coeff(q['terms'],6,q['output_dim'],6);R0=dict(kind=kind,seed=r0,count=n,goal=q['goal'],type=q['type'],plane=q['plane'],source=q['source_recipe'],terms=T);Rs.append(R0);print({k:v for k,v in R0.items()if k not in ('source','terms')},flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),orbits=str(a.orbits),seed_count=len(R),seed_counts=[[*k,z]for k,z in S.items()],verified=Rs,scope='Every stored projection evaluated over F2; independent per-target rank-neutral flips with bounded plus detours, no equation sharing between distinct targets. Any hit proves an actual quotient upper bound only. No result from timeout or search absence is a lower bound.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
