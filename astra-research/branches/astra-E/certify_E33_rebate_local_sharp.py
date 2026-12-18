"""Sharp 18-product local rebate lower bound by three successive substitutions."""
from pathlib import Path
from itertools import product
import json
from sympy import Matrix
HERE=Path(__file__).resolve().parent
B=HERE.parent/'astra-B'

def run():
    p=HERE/'E33-bulk-trace-expansion.json';D=json.load(open(p));A,C=D['two_rebate_output_matrices'];Q=Matrix([a+b for a,b in zip(A,C)]);assert Q.rank()==6
    W=[]
    for r,c,j,i in D['repeated_pair_templates']:
        I=(i,) if j=='row' else r;J=(i,) if j=='col' else c
        W.append([int(a in I and b in J) for a,b in product(range(4),repeat=2)])
    N=Matrix(W);assert N.rank()==6
    P=N.T*Q;assert P.rank()==6
    B1=json.load(open(B/'E20-BOUNDARY-COMPLETION-QM.json'));F=[]
    for (out,left,right),q in B1['fill']:
        a,b=left[1],right[1]
        if a>=6 and b>=6 and a!=b:F.append((out,left,right,q))
    assert not F
    data=dict(repeated_pair_rank=N.rank(),moment_effective_rank=Q.rank(),moment_slice_map_rank=P.rank(),decomposition_terms_each_orientation=18,
      lower_bound_each_orientation=3*P.rank(),lower_bound_two_directions=6*P.rank(),B1_fill_ordinary_offdiag_changes=F,lemma='Choose dim(W_A) decomposition terms whose W_A projections form a basis, quotient A by these vectors while fixing D_A, then repeat B. The C moment slices are untouched and remain independent. Rank lower is sum of the three high-grade dimensions.')
    (HERE/'E33-sharp-local-rebate-certificate.json').write_text(json.dumps(data,indent=2)+'\n');print(data,flush=True)
if __name__=='__main__':run()
