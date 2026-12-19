#!/usr/bin/env python3
"""Finite exact search fixing a third-factor multiset close to the planted code."""
from strassen_nested_7_low_fixed_code import *
from local_factor_code_weight_replay import ranks
import sys

def main(args):
    r0=14 if args.dps else 13;family='dps' if args.dps else 'nested'
    F=json.loads((H/(f'pair49_deep_removals_classified_n{r0}.json' if args.dps else 'pair49_deep_removals_classified_n13_nested7.json')).read_text())
    p0=(H.parent.parent/'rank48-public/full_binary_rank49_population_flips.in') if args.dps else H/'strassen_nested_seed49_5081_7.in'
    S=[tuple(map(int,l.split())) for l in p0.read_text().splitlines()[1:50]];assert len(S)==49
    if args.dps and not args.ids:
      seen=set(json.loads((H/'pair49_n14_checkpoint.json').read_text())['proved_masks'])
      args.ids=[i for i,d in enumerate(F) if d['rank_type']==[8]*3 and any(u not in seen for u in d['masks'])]
    for i in args.ids:
      d=F[i];T=d['terms'];R=d['rank_type'];m=args.mode
      assert R==[r0-6]*3;target=r0-1
      r=ranks(T,R,m);J=[[int((u&v).bit_count()%2) for v in range(1<<R[m])] for u in range(1<<R[m])]
      cols=tuple(sorted(t[m] for t in T));X=set();nonbinary=0
      def new_sets(requirements,k,low=1):
        if not k:
          if not requirements:yield ()
          return
        opts=[v for v in range(low,1<<R[m]) if all(J[u][v] for u,h in requirements if h==k)]
        for v in opts:
          nxt=[(u,h-J[u][v]) for u,h in requirements if h>J[u][v]]
          for W in new_sets(nxt,k-1,v):yield (v,*W)
      for U in combinations(range(len(cols)),args.edit+1):
        base=[v for j,v in enumerate(cols) if j not in U]
        deficiency=[(u,r[u]-sum(J[u][v] for v in base)) for u in range(1,1<<R[m])];needed=[(u,k) for u,k in deficiency if k>0]
        if any(k>args.edit for u,k in needed):nonbinary+=1;continue
        for extra in new_sets(needed,args.edit):
          c=tuple(sorted((*base,*extra)));assert len(c)==target
          assert all(sum(J[u][v] for v in c)>=r[u] for u in range(1,1<<R[m]))
          X.add(c)
      print(i,'candidate code sets',len(X),'rank-screened basic charts',nonbinary,flush=True)
      ff=H/(f'pair49_n14_dps_near_code_type{i}_mode{m}_edit{args.edit}.jsonl' if args.dps else f'strassen_nested_7_n13_near_code_type{i}_mode{m}_edit{args.edit}.jsonl');used=set()
      if ff.exists():
        for l in ff.read_text().splitlines():
          try:q=json.loads(l)
          except json.JSONDecodeError:continue
          if q['result'] is False:used.add(tuple(q['third_code']))
      for j,c in enumerate(sorted(X)):
        if c in used or (args.limit and j>=args.limit):continue
        result,W=solve(T,R,m,c,f'n{r0}_{family}_near_type{i}_mode{m}_edit{args.edit}_index{j}',args.seconds,True)
        q={'type':i,'mode':m,'third_code':c,'terms_mod2':W,'result':result}
        if result is True:
          q['ambient']=[]
          for u in d['masks']:
            omit=set(bits(u));r=fast_relative(S,u,d,r0);P=[t for k,t in enumerate(S) if k not in omit]+[apply_fast(t,r) for t in W];assert len(P)==48 and xor_words(rank1(*x,shape) for x in P)==goal
            chk=member(system_cols(jacobian(P,shape)),residual(P,shape,goal))
            q['ambient'].append({'mask':u,'terms_mod2':P,'compatible_mod4':chk})
            if chk:print(i,u,'MOD4 COMPATIBLE',flush=True)
        with ff.open('a') as f:print(json.dumps(q,separators=(',',':')),file=f,flush=True)
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('ids',type=int,nargs='*');a.add_argument('--dps',action='store_true');a.add_argument('--edit',choices=(0,1,2,3,4),type=int,default=0)
 a.add_argument('--mode',choices=(0,1,2),type=int,default=0);a.add_argument('--seconds',type=int,default=6);a.add_argument('--limit',type=int,default=0)
 main(a.parse_args())
