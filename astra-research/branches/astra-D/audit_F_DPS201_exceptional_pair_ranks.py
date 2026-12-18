"""Look for collapsible pairs and compare addition costs at the three new integer cells."""
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
from itertools import product,combinations
import json
from sympy import Matrix
from audit_F_DPS201_punctured_strassen import counts,rnorm
from audit_F_DPS201_exceptional_integer_emit import norm_key

F=Path('../astra-F/rank48-public')
N='4x4x4_48_201'

def same(a,b):
    if not any(a) or not any(b):return False
    i=next(i for i,v in enumerate(a) if v)
    return bool(b[i] and all(x*b[i]==y*a[i] for x,y in zip(a,b)))

def stats(T):
    R=[]
    for k in range(3):
        q,p=(k+1)%3,(k+2)%3
        M=Matrix([[a*b for a,b in product(V[q],V[p])] for V in T])
        R.append(dict(axis=k,pair_rank=M.rank(),kernel=[[str(x) for x in v] for v in M.T.nullspace()],
                      coincidences=[(i,j) for i,j in combinations(range(len(T)),2) if same(T[i][k],T[j][k])]))
    return R

def main():
    H=json.load(open('audit_F_DPS201_exceptional_punctures_result.json'))
    U={q['parameter']:q for q in json.load(open('audit_F_DPS201_exceptional_closed_tensors_result.json'))}
    V=json.loads((F/(N+'_residual_8cube.json')).read_text())
    pop=json.loads((F/(N+'_residual_rank17_integer_population_verified.json')).read_text())['cells_with_small_Z_points']
    def cost(S):
        E=V['ambient_integer_embeddings'];o=0
        for t in S:
            for a,f in enumerate(t):
                o+=sum(bool(sum(Q(x)*Q(y) for x,y in zip(s,f))) for s in E[a])
        return o+sum(bool(Q(x)) for t in V['frozen_tensor_factorization'] for f in t for x in f)-2*49-16
    baseline=min((cost(p[-1]),p[0]) for p in pop)
    print('best prior 80',baseline,flush=True)
    O=[]
    for w in H:
        t=w['parameter'];D0=U[t]
        T=[[list(map(Q,v)) for v in r] for r in D0['outer_factors']+w['best_found']['local_factors']]
        p=stats(T)
        print(t,p,cost(T),flush=True)
        O.append(dict(param=t,pair_axes=p,additions=cost(T),best_prior_population_additions=baseline,
                      integer_residual_rank=len(T)))
    Path('audit_F_DPS201_exceptional_pair_ranks_result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
