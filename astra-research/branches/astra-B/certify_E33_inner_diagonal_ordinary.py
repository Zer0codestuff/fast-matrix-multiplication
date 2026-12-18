"""Exact Q(m) orbit proof of the diagonal-only inner LITA terms used by E33."""
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-E'))
from five_cut_symbolic import co,vs

def check():
    data=json.loads((HERE/'LITA-COLOURED-DIAGONAL-EXACT-d24.json').read_text())
    G=defaultdict(list)
    for a in data['layouts']['colour-outer']['data']:
        T=a['canonical'];t=T[0],tuple(T[1]),T[2];G[t].append(a['mask'])
    h=Counter();checks=0
    for t,J in sorted(G.items()):
        z={*J};assert len(z)==1;b=J[0];assert b in (1,2,4);phase={1:0,2:1,4:2}[b]
        L=vs(*t[1]);assert len(L)<=1 and len(J)==(data['d']-6 if L else 1)
        n=max(L,default=5)+1
        H=list(product(range(2),(*range(6),*L,n)))
        for u in H:
            for v in H+([(0,n+1),(1,n+1)] if u[1]==n else []):
                if u==v:continue
                q=co(0,phase,t,u,v)
                assert not q,(t,phase,u,v,q)
                checks+=1
        h[phase,len(L)]+=1
    assert all(h[p,0]==22 and h[p,1]==4 for p in (0,1,2))
    q=dict(d_min=13,inner_square_n='2*d',ordinary_count='d-6',checked_coefficient_orbits=checks,
           per_leg_diagonal_only='22+4*(d-6) = 2*n-2',mutually_disjoint_masks=True,
           threshold_scope='At least the pinned diagonal-only terms; any additional vanishing can only improve this bound.',
           outer_factor='Rank48 on all other inner terms, rank28 on a term with a masked leg',
           fused_trace_rank_upper='48*R_LITA(n)-120*n+120',
           whole_bulk_m='2*n',bulk_rank_upper='2*m^3+54*m^2+58*m+312',
           masks=[(p,a,n) for (p,a),n in sorted(h.items())])
    (HERE/'E33-INNER-DIAGONAL-QM-CERTIFICATE.json').write_text(json.dumps(q,indent=2)+'\n')
    print(q,flush=True)

if __name__=='__main__':check()
