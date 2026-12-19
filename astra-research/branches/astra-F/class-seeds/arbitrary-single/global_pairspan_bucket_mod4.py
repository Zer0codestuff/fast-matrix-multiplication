#!/usr/bin/env python3
"""Verify mod-4 attainability of the sampled one-coset rank48 candidates."""
from split_incident_flip import *
from random import Random
import argparse
def main(args):
    F=json.loads((H/(('global_pairspan_bucket_exhaustive_complete.json' if args.complete else 'global_pairspan_bucket_exhaustive_new.json' if args.new else 'global_pairspan_bucket_exhaustive.json') if args.exhaustive else f'global_pairspan_bucket_candidates_{args.seed}.json')).read_text())
    A=[];p=H/(('global_pairspan_bucket_mod4_exhaustive_complete.json' if args.complete else 'global_pairspan_bucket_mod4_exhaustive_new.json' if args.new else 'global_pairspan_bucket_mod4_exhaustive.json') if args.exhaustive else f'global_pairspan_bucket_mod4_{args.seed}.json');u=time.monotonic()
    for i,T in enumerate(F['candidates'][:args.limit]):
        assert len(T)==48
        rhs=residual(T,shape,goal);J=list(jacobian(T,shape))
        if member(system_cols(J),rhs):
            print('MOD4 COMPATIBLE',i,flush=True)
            A.append({'candidate_index':i,'terms_mod2':T})
        if (i+1)%100==0 or i+1==min(len(F['candidates']),args.limit):
            print('tested',i+1,'compatible',len(A),'seconds',round(time.monotonic()-u,1),flush=True)
            p.write_text(json.dumps({'tested':i+1,'candidates':A},separators=(',',':'))+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--seed',type=int,default=201);p.add_argument('--exhaustive',action='store_true');p.add_argument('--new',action='store_true');p.add_argument('--complete',action='store_true');p.add_argument('--limit',type=int,default=400);main(p.parse_args())
