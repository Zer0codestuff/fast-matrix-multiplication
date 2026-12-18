"""Re-diagonalize the true compact complements at all three exceptional parameters."""
from collections import Counter
from itertools import product
from pathlib import Path
from fractions import Fraction as Q
import json
from audit_F_DPS201_reparam_local_diagonal import K,zero,one,ff,compact,locate,align,mul
from audit_F_DPS201_full_rational_family import canon6,torus,add_local,clean,ranks
from audit_F_DPS201_punctured_strassen import counts,rnorm

def run():
    data=json.load(open('audit_F_DPS201_exceptional_closed_tensors_result.json'))
    O=[]
    for case in data[:3]:
        y=case['parameter'];D=[Q(t) for t in case['local_tensor']]
        T={a:K(t) for a,t in zip(product(range(8),repeat=3),D)}
        H,E=compact(T)
        try:
            A,S=locate(H);P,scale,F=align(S)
        except Exception as exc:
            o=dict(parameter=y,type='not-yet-punctured',diagnostic=str(exc))
            print(o,flush=True);O.append(o);continue
        X=[]
        for k in range(3):
            Si=[[scale[4*k+j] if P[k][j]==i else zero for i in range(4)] for j in range(4)]
            X.append([list(map(lambda w:Q(str(w.as_expr())),r)) for r in mul(mul(E[k][1],A[k]),Si)])
        G=[]
        o=dict(parameter=y,type='punctured',exact_nonzeros=[(q,str(z.as_expr())) for q,z in F],
               canonical_embedding=[[[str(t) for t in r] for r in s] for s in X])
        O.append(o);print({a:b for a,b in o.items() if a!='canonical_embedding'},flush=True)
        Path('audit_F_DPS201_exceptional_punctures_result.json').write_text(json.dumps(O,indent=2)+'\n')
        out=[];best=-1
        for j,L in canon6():
            for z in product([Q(1),Q(-1),Q(2),Q(1,2),Q(3),Q(1,3),Q(1,5),Q(5)],repeat=3):
                V=[[[w[0] for w in s] for s in t] for t in add_local(X,torus(L,z))]
                k=clean(V)
                if k>best:
                    best=k;assert counts(V,8)==D
                    sol=dict(category='Strassen deletion',variant=j,torus=[str(a) for a in z],num_clean=k,
                        local_factors=[[[str(a) for a in f] for f in r] for r in V])
                    out.append(sol)
                    print(y,'improved clean',k,flush=True)
                    if k==6:break
            if best==6:break
        o['best_found']=out[-1]
        Path('audit_F_DPS201_exceptional_punctures_result.json').write_text(json.dumps(O,indent=2)+'\n')
    Path('audit_F_DPS201_exceptional_punctures_result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run()
