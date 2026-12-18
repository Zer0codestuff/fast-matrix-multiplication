#!/usr/bin/env python3
"""Independent rank-15 one-mode cover ILP-as-SAT; no backtracking pruning assumptions."""
from residual_sat import CNF
from prepare_fano_coverage import get,D
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195
from collections import Counter
import sys,time,json,itertools
def main(mode,z,budget):
    R=get('4x4x4_48_201',mode);rk=R['rank_each_nonzero_slice'];ff=R['full_rank_fano_planes']
    c=CNF();V={a:[c.new() for i in range(3)] for a in range(1,256)}
    for f in V.values():
        for a,b in zip(f,f[1:]):c.add(a,-b)
    Y=[t for f in V.values() for t in f]
    c.add(c.tally(Y,15));c.add(c.NEG(c.tally(Y,16)))
    for i in range(8):
        c.assert_parity([v for a,x in V.items() if a>>i&1 for v in x],bool(z>>i&1))
    for _,F in ff:
        S=[v for a,x in V.items() if all(not (a&f).bit_count()%2 for f in F) for v in x]
        c.add(c.NEG(c.tally(S,2)))
    pool=IDPool(start_from=c.n+1)
    def inequ(mask):
        S=[v for a,x in V.items() if (a&mask).bit_count()%2==0 for v in x]
        return CardEnc.atmost(lits=S,bound=15-rk[mask-1],vpool=pool,encoding=EncType.seqcounter).clauses
    active={m for m in range(1,256) if rk[m-1]==8}
    # All rows are valid; lazy rows only accelerate a bounded search.
    for m in sorted(active):c.clauses.extend(inequ(m))
    s=Cadical195(bootstrap_with=c.clauses)
    start=time.monotonic();rounds=0
    while True:
        s.conf_budget(budget);r=s.solve_limited()
        print('axis',mode,'xor',z,'round',rounds,'active slice inequalities',len(active),'result',r,
              'stats',s.accum_stats(),'sec',round(time.monotonic()-start,3),flush=True)
        if r is not True:break
        W=set(i for i in s.get_model() if i>0)
        M=[a for a,S in V.items() for u in S if u in W]
        assert len(M)==15
        xx=0
        for a in M:xx^=a
        assert xx==z
        fail={m for m in range(1,256) if sum((a&m).bit_count()%2 for a in M)<rk[m-1]}
        if not fail:
            print('VERIFIED feasible abstract cover',M,flush=True)
            out={'axis':mode,'xor':z,'abstract_cover':M,'slice_checks':255}
            (D/(f'fano_independent_XOR_cover_{mode}_{z}.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
            return
        assert not fail.intersection(active);active.update(fail)
        for m in sorted(fail):s.append_formula(inequ(m))
        rounds+=1
if __name__=='__main__':main(*map(int,sys.argv[1:]))
