#!/usr/bin/env python3
"""Exact first test for the displayed mod-4 representative (not all possible representatives)."""
from lift_core import *
from verify_fmm_f01_completion import completed,full_tensors
from find_rank3_completion import system,solve
import json
from sys import argv


def pack(a):return sum((x&1)<<i for i,x in enumerate(a))


def attempt(terms):
    c,T=full_tensors(terms)
    assert all((u-v)%4==0 for u,v in zip(c,T))
    R=sum(1<<j for j,(u,v) in enumerate(zip(c,T)) if ((u-v)//4)%2)
    shape=(16,16,16);bits2=[tuple(pack(f) for f in ts) for ts in terms]
    J=list(jacobian(bits2,shape));Q=BinaryQuotient.build(J,4096,R)
    out={'rank':len(terms),'jac_rank':len(Q.basis),'residual_weight':R.bit_count()}
    if Q.target:
        m,j=min((Q.lift_dual(1<<j).bit_count(),j) for j in bits(Q.target));z=Q.lift_dual(1<<j)
        assert all(not ((z&v).bit_count()%2) for v in J) and (z&R).bit_count()%2
        out.update({'liftable':False,'dual_weight':m,'dual_rows':list(bits(z))})
    else:
        sol=solve(system(J),R);assert sol is not None
        lift=[[[i for i in w] for w in ts] for ts in terms]
        for j in bits(sol):lift[j//48][j//16%3][j%16]+=4
        F,T=full_tensors(lift);assert all((u-v)%8==0 for u,v in zip(F,T))
        out.update({'liftable':True,'terms':lift,'hamming_changes':sol.bit_count()})
    return out

if __name__=='__main__':
    terms=completed()[0] if len(argv)==1 else json.loads(open(argv[1]).read())['terms']
    print(json.dumps(attempt(terms),indent=2))
