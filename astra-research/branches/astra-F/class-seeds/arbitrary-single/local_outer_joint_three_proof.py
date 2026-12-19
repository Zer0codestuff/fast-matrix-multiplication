#!/usr/bin/env python3
"""Replay an all-mode joint exterior obstruction as a checkable ASCII DRAT."""
from local_outer_joint_three_sat import *
from pysat.solvers import Cadical195

def main(args):
    S=read(args.name);R=residual(S,shape,goal)
    data=bound_data(S,R,args.mask,args.budget)
    assert data is not None
    Q,c,aux=cnf_data(data,False);assert not Q.xors
    p=H/f'joint_three_{args.name}_{args.budget}_{args.mask}_cadical'
    p.with_suffix('.cnf').write_text(f'p cnf {Q.n} {len(Q.clauses)}'+chr(10)+chr(10).join(' '.join(map(str,row+[0])) for row in Q.clauses)+chr(10))
    s=Cadical195(bootstrap_with=Q.clauses,with_proof=True)
    s.conf_budget(args.conflicts);ans=s.solve_limited()
    print('SAT',ans,'vars',Q.n,'clauses',len(Q.clauses),'stats',s.accum_stats(),flush=True)
    if ans is False:
        p.with_suffix('.drat').write_text(chr(10).join(s.get_proof())+chr(10))
    elif ans is True:
        V={x for x in s.get_model() if x>0};print('ranks',eval_solution(V,c,data),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--name',default='C3');a.add_argument('--budget',type=int,default=10)
    a.add_argument('--mask',type=int,default=571504395266);a.add_argument('--conflicts',type=int,default=600000)
    main(a.parse_args())
