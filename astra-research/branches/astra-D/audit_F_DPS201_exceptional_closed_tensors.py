"""Compute exact local complements at the apparent poles, after gauge regularization."""
from collections import Counter
from itertools import product
from pathlib import Path
from fractions import Fraction as Q
import json
from sympy import Matrix
from audit_F_DPS201_full_rational_poles import regularize,ff,counts,rnorm

def plain(V):
    return [[[str(x) for x in f] for f in r] for r in V]
def run():
    data=json.load(open('audit_F_DPS201_reparam_exact_result.json'))
    V=[[[ff(t) for t in f] for f in q] for i,q in enumerate(data['recovered_factors']) if i not in data['local_inds']]
    M=[Q(int(z)) for z in json.load(open('../astra-F/rank48-public/4x4x4_48_201_residual_8cube.json'))['residual']]
    ex=[Q(-3,4),Q(3,8),Q(3,2),None]
    O=[]
    for z in ex:
        A=[regularize(T,z) for T in V]
        vals=[a for a,_ in A]
        o=dict(parameter=str(z) if z is not None else 'infinity',outer_valuations=vals)
        if any(a<0 for a,_ in A):O.append(o);continue
        X=[a for w,a in A if not w]
        c=sum(rnorm(a)[0].denominator==1 for a in X)
        R=[x-y for x,y in zip(M,counts(X,8))]
        fs=[]
        for k in range(3):
            a,b=(k+1)%3,(k+2)%3
            def col(i,j):
                z=[0,0,0];z[a]=i;z[b]=j
                W=[]
                for l in range(8):
                    z[k]=l; W.append(R[64*z[0]+8*z[1]+z[2]])
                return W
            Y=Matrix([col(i,j) for i,j in product(range(8),repeat=2)]).T
            fs.append(Y.rank())
        o|=dict(outer_active=len(X),outer_integer=c,local_exact_dims=fs,outer_factors=plain(X),local_tensor=list(map(str,R)))
        O.append(o);print({a:b for a,b in o.items() if a not in ('outer_factors','local_tensor')},flush=True)
    Path('audit_F_DPS201_exceptional_closed_tensors_result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run()
