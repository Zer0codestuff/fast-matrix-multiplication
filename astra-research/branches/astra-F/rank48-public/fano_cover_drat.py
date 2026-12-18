#!/usr/bin/env python3
"""Independent SAT cardinality proof ruling out a 14-direction multiplicity cover."""
from pathlib import Path
from collections import Counter
import gzip,hashlib,sys,json,time
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'sat-local/vendor'))
from pysat.solvers import Cadical195
from pysat.card import CardEnc,EncType
from prepare_fano_coverage import get
for case0 in sys.argv[1:] or ['2']:
    case=int(case0);name=('4x4x4_48_201','4x4x4_48_canonical')[case//3];axis=case%3
    S=get(name,axis);Q=S['factor_directions_not_annihilating_any_plane']
    V={v:(2*i+1,2*i+2) for i,v in enumerate(sorted(Q))}
    clauses=[[-b,a] for a,b in V.values()];n=2*len(V)
    def add(lits,k):
        global n
        if k>=len(lits):return
        if k<0:clauses.append([]);return
        P=CardEnc.atmost(lits=lits,bound=k,top_id=n,encoding=EncType.seqcounter)
        clauses.extend(P.clauses);n=P.nv
    for i in range(16):
        for k in range(1,8):
            K=[x for v in Q if Q[v][i]==k for x in V[v]]
            add(K,2);add([-x for x in K],len(K)-2)
    flat=set(x for F0,b in S['full_rank_fano_planes'] for x in F0)
    for x,r in enumerate(S['rank_each_nonzero_slice'],1):
        if x not in flat:add([i for v in Q if not (x&v).bit_count()%2 for i in V[v]],14-r)
    m={'case':case,'scheme':name,'axis':axis,'total_clauses':len(clauses),'variables':n,
       'encoding':'independent cardinality formulation with sequential counters, two counts per Fano pattern, slice rank lower bounds'}
    print(m,flush=True)
    t=time.monotonic()
    with Cadical195(bootstrap_with=clauses,with_proof=True) as C:
        C.conf_budget(300000)
        res=C.solve_limited();m.update({'solver_sat_result':res,'solver_stats':C.accum_stats(),'elapsed_solver_seconds':time.monotonic()-t})
        if res is False:
            cnf=('p cnf %d %d\n'%(n,len(clauses))+'\n'.join(' '.join(map(str,c+[0])) for c in clauses)+'\n').encode()
            drat=('\n'.join(C.get_proof())+'\n').encode()
            pf=D/'proofs';f='unrestricted_residual_rank14_fano_multiplicity_case'+str(case)
            (pf/(f+'.cnf.gz')).write_bytes(gzip.compress(cnf,mtime=0))
            (pf/(f+'.drat.gz')).write_bytes(gzip.compress(drat,mtime=0))
            m.update({'proof_file_prefix':f,'cnf_sha256':hashlib.sha256(cnf).hexdigest(),'drat_sha256':hashlib.sha256(drat).hexdigest()})
        print(m,flush=True)
        (D/(name+f'_fano_axis{axis}_rank14_sat.json')).write_text(json.dumps(m,indent=2)+'\n')
