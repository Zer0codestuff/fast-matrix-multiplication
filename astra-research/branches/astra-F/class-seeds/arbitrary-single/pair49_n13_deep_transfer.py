#!/usr/bin/env python3
"""Verify any positive deep local rank-12 model in its DPS201 ambient placements."""
from pair49_n12_local_fano import fast_relative,apply_fast
from pair49_shrink import *
import argparse

def main(args):
    F=json.loads((H/args.bounds).read_text())['types']
    Z=json.loads((H/args.model).read_text())
    assert Z['result'] is True and len(Z['terms_mod2'])==args.radius-1
    D=F[Z['deep_type']];assert D['masks']==Z['old_masks']
    R=D['rank_type'];T=Z['terms_mod2'];old=D['terms']
    assert xor_words(rank1(*x,R) for x in T)==xor_words(rank1(*x,R) for x in old)
    A=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();S=[tuple(map(int,l.split())) for l in A[1:50]]
    J=[];cnt=Counter()
    for u in D['masks']:
        I=set(bits(u));base=[x for i,x in enumerate(S) if i not in I]
        P0=fast_relative(S,u,D,args.radius)
        assert {apply_fast(x,P0) for x in old}=={S[i] for i in I}
        U=base+[apply_fast(x,P0) for x in T]
        assert len(U)==48 and not {S[i] for i in I}&set(U)
        assert xor_words(rank1(*x,shape) for x in U)==goal
        q=member(system_cols(jacobian(U,shape)),residual(U,shape,goal))
        item={'mask':u,'verified_binary':True,'compatible_mod4':q,'terms_mod2':U}
        cnt['binary']+=1;cnt['mod4']+=q;J.append(item)
        if q:print('MOD4 COMPATIBLE',Z['deep_type'],u,flush=True)
    file=H/(Path(args.model).stem+'_ambient.json')
    file.write_text(json.dumps({'counts':cnt,'results':J},separators=(',',':'))+chr(10))
    print(dict(cnt),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('model');a.add_argument('--radius',type=int,default=13);a.add_argument('--bounds',default='pair49_n13_deep_prepass_lineonly.json')
    main(a.parse_args())
