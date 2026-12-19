#!/usr/bin/env python3
"""Try compressed centroid block decompositions and check exact ambient products."""
from pair49_n13_deep_exact_sat import *
from pair49_n12_local_fano import fast_relative,apply_fast
from types import SimpleNamespace
import argparse

def main(args):
    F=json.loads((H/'strassen_nested_7_n13_blocks.json').read_text())
    D=json.loads((H/'pair49_deep_removals_classified_n13_nested7.json').read_text())
    S=[tuple(map(int,l.split())) for l in (H/'strassen_nested_seed49_5081_7.in').read_text().splitlines()[1:]]
    for x in F:
        if args.types and x['type'] not in args.types:continue
        X=D[x['type']];R=X['rank_type'];T=X['terms']
        B=x['blocks']
        lift=lambda t,Q:tuple(xor_words(row[j] for j in bits(v)) for v,row in zip(t,Q))
        assert xor_words(rank1(*lift(t,d['embedding']),R) for d in B for t in d['terms'])==xor_words(rank1(*x,R) for x in T)
        out=[]
        for j,d in sorted(enumerate(B),key=lambda q:q[1]['rank_bound'][0]):
          bound=d['rank_bound'][0]
          for r in range(bound,8):
            K={**d,'rank_type':d['shape'],'masks':[],'certificate':{'lower':r}}
            a=SimpleNamespace(rank=r,strong=True,seconds=args.seconds,tag=f'_block{j}_rank{r}',file_prefix='strassen_nested_7_n13_block_solver')
            q=run(K,x['type'],a)
            if q['result'] is False:continue
            if q['result'] is True:
                out.extend(lift(t,d['embedding']) for t in q['terms_mod2'])
                break
            print('Unknown block target',x['type'],j,r,flush=True)
            out=None;break
          if out is None:break
        if not out:continue
        assert xor_words(rank1(*x,R) for x in out)==xor_words(rank1(*x,R) for x in T)
        print(x['type'],'verified direct sum local rank',len(out),flush=True)
        if len(out)>12:continue
        A=[]
        for u in X['masks']:
            M=set(bits(u));r=fast_relative(S,u,X,13)
            Y=[t for j,t in enumerate(S) if j not in M]+[apply_fast(t,r) for t in out]
            assert len(Y)<=48 and xor_words(rank1(*t,shape) for t in Y)==goal
            f=member(system_cols(jacobian(Y,shape)),residual(Y,shape,goal))
            if f:print('MOD4 COMPATIBLE',x['type'],u,flush=True)
            A.append({'mask':u,'terms_mod2':Y,'compatible_mod4':f})
        p=H/f'strassen_nested_7_n13_block_candidate_{x["type"]}.json'
        p.write_text(json.dumps(A,separators=(',',':'))+chr(10))
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--seconds',type=int,default=80);a.add_argument('--types',type=int,nargs='*')
    main(a.parse_args())
