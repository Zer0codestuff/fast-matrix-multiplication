#!/usr/bin/env python3
"""Exact disjoint substitution SAT after binary uniqueness and nonconcise split reductions."""
from pair49_n13_deep_exact_sat import *
import argparse

def main(args):
    F=json.loads((H/f'deep_removals_types_{args.name}_n{args.radius}{args.classes}.json').read_text())
    args.rank=args.radius+1;args.disjoint=True
    for i in args.ids:
        d=F[i]
        Q,X,target=encode(d,args)
        root=H/f'rank47_local_exact_{args.name}_n{args.radius}_{i}_s{int(args.strong)}'
        L=[' '.join(map(str,row+[0])) for row in Q.clauses]
        L+=['x'+' '.join(map(str,([R[0] if b else -R[0]]+R[1:]+[0]))) for R,b in Q.xors]
        f=root.with_suffix('.cnf' if args.plain_cnf else '.xcnf')
        f.write_text(f'p cnf {Q.n} {len(L)}'+chr(10)+chr(10).join(L)+chr(10))
        if args.plain_cnf:
            from pysat.solvers import Cadical195
            S=Cadical195(bootstrap_with=Q.clauses,with_proof=True);S.conf_budget(args.conflicts)
            ans=S.solve_limited()
            if ans is False:root.with_suffix('.drat').write_text(chr(10).join(S.get_proof())+chr(10))
            V={v for v in S.get_model() if v>0} if ans is True else set()
        else:
            bs=[p for p in (H.parent.parent/'sat-local/cms/build').rglob('cryptominisat5') if p.is_file()]
            assert len(bs)==1
            try:
                g=subprocess.run([str(bs[0]),'--verb=0','--threads=1','--maxtime='+str(args.seconds),str(f)],encoding='utf-8',capture_output=True,timeout=args.seconds+20)
                R=g.stdout+g.stderr
            except subprocess.TimeoutExpired as e:
                R=(e.stdout or b'').decode() if not isinstance(e.stdout,str) else e.stdout
            root.with_suffix('.solver.log').write_text(R)
            ans=True if 's SATISFIABLE' in R else False if 's UNSATISFIABLE' in R else None
            V={int(x) for l in R.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
        sol=None
        if ans:
            sol=[tuple(sum((1<<j) for j,v in enumerate(t) if v in V) for t in z) for z in X]
            assert len(sol)==args.rank and all(all(x) for x in sol)
            assert xor_words(rank1(*x,d['rank_type']) for x in sol)==target
            assert not ({tuple(x) for x in sol}&{tuple(x) for x in d['terms']})
        root.with_suffix('.json').write_text(json.dumps({'type':i,'rank':args.rank,'result':ans,'terms_mod2':sol},separators=(',',':'))+chr(10))
        print('result',i,ans,flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--name',default='C3');a.add_argument('--radius',type=int,default=9);a.add_argument('--classes',default='')
    a.add_argument('ids',type=int,nargs='+');a.add_argument('--strong',action='store_true');a.add_argument('--seconds',type=int,default=180)
    a.add_argument('--plain-cnf',action='store_true');a.add_argument('--conflicts',type=int,default=1000000);main(a.parse_args())
