"""Factor exact slice determinant forms in the remaining 5x5x5 packets."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import gzip,json,sys
from sympy import Poly,QQ,symbols,factor_list
from merge_weighted_pairs_exact import load,read
from rankone_slice_locus_packets import exact_rows
from singular_slice_centroid_packets import det,polynomial_product
HERE=Path(__file__).resolve().parent


def poly(T,axis):
    a,b,c=axis,(axis+1)%3,(axis+2)%3;n=len(T[a]);k=len(T[a][0]);S=defaultdict(F)
    for ds in combinations(range(k),n):
        q=det([[x[i] for i in ds] for x in T[b]])*det([[x[i] for i in ds] for x in T[c]])
        if q:
            fs=[tuple(T[a][j][i] for j in range(n)) for i in ds]
            for I,v in polynomial_product(fs).items():S[I]+=q*v
    return {i:v for i,v in S.items() if v}


def run(p):
    X=json.load(open(HERE/(Path(p).name.removesuffix('.txt.gz')+'-singular-slice-centroid.json')));B=[r for r in X if sorted(r['determinant_nonzero_monomials']).count(0)==1];ids={k for R in B for k in R['ids']};Q={}
    with gzip.open(p,'rt') as s:
        load(s)
        for i,L in enumerate(s):
            if i in ids:Q[i]=read(L)
    y=symbols('a b c d e');res=[];C=Counter()
    for R in B:
        h=R['ids'];q=[Q[i] for i in h];T=[]
        for j in range(3):
            A=[dict(U[j]) for w,U in q];I=sorted({x for a in A for x in a});F0=[[a.get(k,0)*(w if j==0 else 1) for (w,_),a in zip(q,A,strict=True)] for k in I];W,_=exact_rows(F0);assert len(W)==5;T.append(W)
        O=[]
        for z in range(3):
            v=poly(T,z)
            if not v:O.append(None);continue
            p0=Poly.from_dict(v,y,domain=QQ);a,B0=factor_list(p0);O.append([[str(p.as_expr()),m,p.total_degree()] for p,m in B0])
        counts=[sum(m for _,m,t in V if t==1) for V in O if V is not None];assert len(counts)==2
        # When kernel supports of the two remaining modes are disjoint, the
        # total count must be >=6. If they intersect, each count must be >=4.
        cases=[sum(counts)>=6,min(counts)>=4]
        res.append(dict(ids=h,det_factors=O,linear_counts=counts,possible_cases=cases,obstruction=not any(cases)));C[tuple(counts)]+=1
    print(dict(C),flush=True);print('ruled out',sum(q['obstruction'] for q in res),'of',len(res),flush=True)
    (HERE/(Path(p).name.removesuffix('.txt.gz')+'-singular-mode-determinant-factors.json')).write_text(json.dumps(res,indent=2))

if __name__=='__main__':run(sys.argv[1])
