#!/usr/bin/env python3
"""Multi-rank concise exact tests for lower-marginal Strassen-squared gadgets."""
from pair49_n14_low_two_step import scan
from pair49_n13_deep_exact_sat import *
from pair49_n13_eligible_peeling import examine as peel
from pair49_n14_direction_plane import examine as directions
from pair49_n12_local_fano import fast_relative,apply_fast
from deep_n10_C5_fano_queue import spectral_score
from types import SimpleNamespace
import argparse

def main(args):
    n=args.radius;target=n-1
    F=json.loads((H/f'pair49_deep_removals_classified_n{n}.json').read_text())
    Q=json.loads((H/f'pair49_n{n}_low_prepass.json').read_text())['types']
    low={q['type']:q for q in Q if not q['proved_no_binary']}
    J=H/f'pair49_dps_n{n}_low_multirank.jsonl';done=set()
    if J.exists():
      for l in J.read_text().splitlines():
        try:u=json.loads(l)
        except json.JSONDecodeError:continue
        if u['closed'] or u.get('models'):done.add(u['type'])
    S=[tuple(map(int,l.split())) for l in (H.parent.parent/'rank48-public/full_binary_rank49_population_flips.in').read_text().splitlines()[1:50]]
    for i,d in sorted(enumerate(F),key=lambda y:(-len(y[1]['masks']),y[0])):
      T,R=d['terms'],d['rank_type'];M=max(R)
      if i in done or i not in low or M>args.maxdim or (args.ids and i not in args.ids):continue
      if args.below and low[i]['certificate']['lower']>=target:continue
      tim=time.monotonic();L=threshold_bound(T,R,target+1)
      lower=max(L[0],M+3);ranks=[]
      for m in range(3) if lower<=target else ():
        z=scan(T,R,m,target-1)
        if args.strong:
          for u,v in z.items():
            if v[0]>=target:continue
            Q,D=projected(T,R,m,[u]);y=threshold_bound(Q,D,target,m)
            if y[0]>v[0]:z[u]=y
        ranks.append(z)
      rec={'type':i,'shape':R,'masks':d['masks'],'closed':False,'ordinary':L,'interval_start':lower,'rank_records':[]}
      st='proved'
      for r in range(lower,target+1):
        B={'lower':r,'ordinary':L,'substitution':[],'distinct_cuts':[]}
        d.update(type=i,certificate=B,proved_no_binary=False)
        eligible=[]
        for m,z in enumerate(ranks):
            A=[u for u,b in z.items() if b[0]<r];eligible.append(A)
            B['substitution'].append((m,len(A),all(b[0]>=r-1 for b in z.values()),z))
        C={'rank':r,'directions':B}
        rec['rank_records'].append(C)
        if any(len(system_cols(A))<R[m] or (len(A)<r and all(z[0]>=r-1 for z in ranks[m].values())) for m,A in enumerate(eligible)):
            C['reason']='directions';continue
        if M+3==r:
            m=min((k for k in range(3) if R[k]==M),key=lambda k:spectral_score(T,R,k,eligible))
            a,b=(m+1)%3,(m+2)%3
            engine='deep_local_fano_signal128.run' if max(R)>8 else 'deep_local_fano_signal_cached.run'
            argv=[str(H/engine),*map(str,(m,R[a],R[b],M,r,len(T),1)),'filters']
            inp=' '.join(map(str,[v for x in T for v in x]+[v for k in (a,b,m) for v in (len(eligible[k]),*eligible[k])]))+chr(10)
            try:p=subprocess.run(argv,input=inp,encoding='utf-8',capture_output=True,timeout=args.seconds)
            except subprocess.TimeoutExpired:p=None
            if p is not None and p.returncode==0:
                L0=p.stdout.splitlines();assert L0[-1].startswith('summary ')
                models=[]
                for l in L0:
                    if not l.startswith('NEW '):continue
                    V=list(map(int,l.split()[1:]));X=tuple(tuple(V[j:j+3]) for j in range(0,len(V),3))
                    assert len(X)==r and xor_words(rank1(*x,R) for x in X)==xor_words(rank1(*x,R) for x in T)
                    models.append(X)
                C.update(reason='Fano',fano_summary=L0[-1],fano_stderr=p.stderr)
                if models:
                    rec['models']=models;st='positive';break
                continue
        p=peel(d,SimpleNamespace(rank=r,timeout=10,quick=True,multiplicity=True))
        p.update(type=i,masks=d['masks']);C['degree_peel']=p
        if p['closed']:C['reason']='degree';continue
        q=directions(d,SimpleNamespace(rank=r,conflicts=250000,max_rows=110,max_allowed=200,timeout=16,plane_deficit=2,
                              slice_count=44,cross=True,cross_data={i:p},tag=f'_rank{r}',proof_prefix=f'pair49_dps_n{n}_low_multirank_direction'))
        C['same_mode']=q
        if q['closed']:C['reason']='plane_DRAT';continue
        B['pair_cuts']=p.get('rankdata',[])
        B['same_mode_forbidden_pairs']=q['plane_pairs'];B['forced_cap1']=q['cap1'];B['banned_directions']=q['banned']
        if not args.exact:st='not solved';break
        cp=SimpleNamespace(rank=r,radius=n,strong=True,seconds=args.seconds,tag=f'_rank{r}',disjoint=True,file_prefix=f'pair49_dps_n{n}_low_multirank_exact')
        ans=run(d,i,cp);C['SAT']=ans
        if ans['result'] is False:C['reason']='exact_CP';continue
        if ans['result'] is True:rec['models']=[ans['terms_mod2']];st='positive';break
        st='UNKNOWN';break
      if st=='proved':
        rec['closed']=True;rec['reason']='all_possible_ranks'
      if st=='positive':
        T0=list(map(tuple,T));models=rec['models'];rec['ambient']=[]
        for u in d['masks']:
            M0=set(bits(u));r=fast_relative(S,u,d,n)
            assert {apply_fast(x,r) for x in T0}=={S[j] for j in M0}
            for C0 in models:
                A=[x for j,x in enumerate(S) if j not in M0]+[apply_fast(x,r) for x in C0]
                assert len(A)<=48 and xor_words(rank1(*x,shape) for x in A)==goal
                f=member(system_cols(jacobian(A,shape)),residual(A,shape,goal))
                if f:print('MOD4 COMPATIBLE',i,u,len(A),flush=True)
                rec['ambient'].append({'mask':u,'terms_mod2':A,'compatible_mod4':f})
      with J.open('a') as f:print(json.dumps(rec,separators=(',',':')),file=f,flush=True)
      print(i,R,len(d['masks']),st,[(x['rank'],x.get('reason')) for x in rec['rank_records']],round(time.monotonic()-tim,3),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--radius',type=int,default=14)
    a.add_argument('--maxdim',type=int,default=8);a.add_argument('--below',action='store_true');a.add_argument('--strong',action='store_true');a.add_argument('--exact',action='store_true')
    a.add_argument('--seconds',type=int,default=120);a.add_argument('--ids',type=int,nargs='*');main(a.parse_args())
