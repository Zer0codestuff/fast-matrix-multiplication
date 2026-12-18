#!/usr/bin/env python3
"""C-direction cover repair and exact binary A/B reconstruction near the rational residual."""
from pathlib import Path
from fractions import Fraction
from collections import Counter
import json,itertools,sys,time
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'sat-local/vendor'))
from pysat.solvers import Cadical195,Minicard
from fractional_term_graph import primitive
from prepare_fano_coverage import get
from residual_sat import CNF
from lift_core import xor_words,rank1,bits

def masks(f):return sum((a&1)<<j for j,a in enumerate(f))
def encode_ab(T,V):
    c=CNF();X=[]
    for _ in V:
        X.append(([c.new() for i in range(8)],[c.new() for i in range(8)]))
    rows=[[] for _ in range(512)]
    for (A,B),u in zip(X,V):
        par=list(bits(u))
        for i,j in itertools.product(range(8),repeat=2):
            z=c.AND(A[i],B[j])
            for k in par:rows[64*i+8*j+k].append(z)
    for x,y in zip(rows,T):c.assert_parity(x,y)
    return c,X
def run(name,limit=20):
    D0=json.loads((D/(name+'_residual_8cube.json')).read_text());T=[x&1 for x in D0['residual']]
    H=[[[Fraction(v) for v in m] for m in r] for r in D0['residual_rational_rank16']]
    C=[masks(row[2]) for _,row in primitive(H)];assert len(C)==len(set(C))==16
    Q=get(name,2);rk=Q['rank_each_nonzero_slice']
    weighted=lambda U,x:sum((u&x).bit_count()%2 for u in U)
    defect={x:r-weighted(C,x) for x,r in enumerate(rk,1) if r>weighted(C,x)}
    print('original C masks',C,'bad slices rank deficit',defect,flush=True)
    b=list(defect);assert len(b)==3 and b[0]^b[1]^b[2]==0 and set(defect.values())=={4}
    p=lambda v:sum(((x&v).bit_count()%2)<<j for j,x in enumerate(b[:2]))
    I=[v for v in C if p(v)==0];F=[v for v in C if p(v)!=0];assert len(I)+len(F)==16
    new={u:[len(I)+1+2*j,len(I)+2+2*j] for j,u in enumerate(v for v in range(1,256) if p(v))}
    kept={v:j+1 for j,v in enumerate(I)}
    ranges=list(range(1,len(I)+1))+[x for vs in new.values() for x in vs]
    out={'scheme':name,'lower_bound_changes':6,'original_C_masks':C,'bad_slices_deficit':defect,'tested_C_code_candidates':0,'constrained_pair_factor_solver_results':Counter(),'covers':[]}
    with Minicard() as M:
        def equal(K,x):M.add_atmost(K,x);M.add_atmost([-t for t in K],len(K)-x)
        for u,(i,j) in new.items():M.add_clause([i,-j])
        equal(list(kept.values()),len(I)-6)
        for z in range(1,4):equal([q for u,t in new.items() if p(u)==z for q in t],2)
        for x,r in enumerate(rk,1):
            # 16 total, two preserved; more than (16-r) missed positions is impossible.
            miss=[t for v,t in kept.items() if not (v&x).bit_count()%2]
            miss.extend(q for u,t in new.items() if not (u&x).bit_count()%2 for q in t)
            M.add_atmost(miss,16-r-sum(not (v&x).bit_count()%2 for v in F))
        for i in range(limit):
            M.conf_budget(30000);p0=M.solve_limited()
            if p0 is not True:out['abstract_cover_search_result']=p0;break
            W={x for x in M.get_model() if x>0}
            V=F+[v for v,t in kept.items() if t in W]+[u for u,t in new.items() for q in t if q in W]
            assert len(V)==16 and all(weighted(V,x)>=r for x,r in enumerate(rk,1))
            out['tested_C_code_candidates']+=1
            base,X=encode_ab(T,V)
            start=time.monotonic()
            with Cadical195(bootstrap_with=base.clauses) as S:
                S.conf_budget(40000);res=S.solve_limited();s=S.accum_stats()
                if res:
                    Y={v for v in S.get_model() if v>0}
                    factors=[(sum((a in Y)<<j for j,a in enumerate(A)),sum((b in Y)<<j for j,b in enumerate(B)),u) for (A,B),u in zip(X,V)]
                    assert xor_words(rank1(*x,(8,8,8)) for x in factors)==sum(t<<j for j,t in enumerate(T))
                    out['exact_binary_factors']=factors
            rec={'c_masks':V,'solver_result':res,'solver_stats':s,'seconds':time.monotonic()-start}
            print(i,rec,flush=True);out['covers'].append(rec)
            out['constrained_pair_factor_solver_results'][str(res)]+=1
            if res:break
            M.add_clause([-x if x in W else x for x in ranges])
    (D/(name+'_near_rational_C_at_distance6.json')).write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items() if k!='covers'},flush=True)
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',int(sys.argv[2]) if len(sys.argv)>2 else 20)
