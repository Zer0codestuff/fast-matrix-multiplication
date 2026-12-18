#!/usr/bin/env python3
"""Feasibility of factor multiplicities subject to all binary slice-rank inequalities."""
from pathlib import Path
import sys,json,time,argparse
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'sat-local/vendor'))
from pysat.solvers import Minicard
from residual_structure import slices,choose_comb,rank
from collections import Counter
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--scheme',default='4x4x4_48_201');p.add_argument('--axis',type=int,default=0);p.add_argument('--r',type=int,default=14)
    p.add_argument('--ceil-full-rank-min',type=int,default=8);p.add_argument('--budget',type=int,default=100000)
    a=p.parse_args()
    X=json.loads((D/(a.scheme+'_residual_8cube.json')).read_text())['residual']
    S=slices(X,a.axis);rs={x:rank(choose_comb(S,x)) for x in range(1,256)}
    caps={v:a.r-max(r for x,r in rs.items() if not (x&v).bit_count()%2) for v in range(1,256)}
    L={};allv=[]
    with Minicard() as M:
        for v,cap in caps.items():
            w=[len(allv)+1+j for j in range(cap)];L[v]=w;allv+=w
            for x,y in zip(w,w[1:]):M.add_clause([x,-y])
        M.add_atmost(allv,a.r)
        M.add_atmost([-v for v in allv],len(allv)-a.r)
        for x,r in rs.items():
            if r==8:r=max(r,a.ceil_full_rank_min)
            M.add_atmost([j for v,w in L.items() if not (x&v).bit_count()%2 for j in w],a.r-r)
        M.conf_budget(a.budget);t=time.monotonic();z=M.solve_limited();stats=M.accum_stats()
        out={'source':a.scheme,'abstract_slice_covering_feasibility_only':True,'caps':dict(Counter(caps.values())),'axis':a.axis,'r':a.r,'min_invertible_slice_support_imposed':a.ceil_full_rank_min,'result':z,'solver_stats':stats,'seconds':time.monotonic()-t}
        if z:
            p0=set(j for j in M.get_model() if j>0);m={v:sum(j in p0 for j in w) for v,w in L.items()}
            assert sum(m.values())==a.r
            h={x:sum(n for v,n in m.items() if (x&v).bit_count()%2) for x in rs}
            assert all(h[x]>=r for x,r in rs.items())
            assert min(h[x] for x in rs if rs[x]==8)>=a.ceil_full_rank_min
            out['abstract_cover']={v:n for v,n in m.items() if n}
        print(out,flush=True)
        file=D/(a.scheme+f'_abstract_slice_cover_r{a.r}_min{a.ceil_full_rank_min}_a{a.axis}.json')
        file.write_text(json.dumps(out,indent=2)+'\n')
