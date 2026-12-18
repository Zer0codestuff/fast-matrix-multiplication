"""Verify E19 marked-orbit coefficient functions without any fitting."""
from collections import defaultdict,Counter
import json
from sympy import Poly,QQ,symbols,sympify
import certify_marked_symbolic as z
from certify_marked_symbolic import K,zero,one,HERE,as_tuple,orbcol

if __name__=='__main__':
    z.F=z.apply_setup();data=json.load(open(HERE/'marked-symbolic-relations.json'));m=symbols('m');report=[]
    for r in data:
        p=as_tuple(r['pivot']);A={as_tuple(k):K.from_expr(sympify(v)) for k,v in r['relation']};assert p in A and A[p]==1
        assert all(6 in t[1] for t in A)
        assert all(t[0]!='boundary' or t[2] not in (8,11) or t==p for t in A)
        D={Poly(q.denom.as_expr(),m,domain=QQ).monic() for q in A.values()};assert not any(k.q==1 and k>=7 for p in D for k in p.ground_roots())
        H=defaultdict(lambda:zero)
        for k,q in A.items():
            for i,v in orbcol(k).items():H[i]+=v*q
        assert not any(H.values());assert len(H)==r['exact_rows']
        line=dict(pivot=p,coefficient_orbits=len(H),support=len(A),coefficients=dict(Counter(map(str,A.values()))),
                  denominator_polynomials=sorted(str(p.as_expr()) for p in D));report.append(line);print(json.dumps(line),flush=True)
    assert {q['pivot'] for q in report}=={('boundary',(6,),8),('boundary',(6,),11)}
    (HERE/'marked-symbolic-relations-verification.json').write_text(json.dumps(report,indent=2))
