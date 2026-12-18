"""Uniform no pair-dependency evidence for arbitrary refactors of the punctured block at integer parameters."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import json
from sympy import Matrix
from audit_F_DPS201_rank17_local_torus import setup
from audit_F_DPS201_punctured_strassen import counts
from verify_tensor import read

def cmd():
    F=Path('../astra-F/rank48-public')
    D=json.load(open('audit_F_DPS201_exceptional_closed_tensors_result.json'))
    ind,coordinates,weights,W,T0,patterns=setup()
    start=[T0[i] for i in range(len(T0)) if i not in ind]
    punct=counts([T0[i] for i in ind],8)
    D=[dict(parameter='0',outer_factors=start,local_tensor=punct,outer_integer=11),*D[:3]]
    O=[]
    for case in D:
        T=[[list(map(Q,v)) for v in U] for U in case['outer_factors']]
        P=list(map(Q,case['local_tensor']))
        U=[]
        for k in range(3):
            a,b=(k+1)%3,(k+2)%3
            def col(i,j):
                z=[0,0,0];z[a]=i;z[b]=j
                q=[]
                for l in range(8):
                    z[k]=l;q.append(P[64*z[0]+8*z[1]+z[2]])
                return q
            W=Matrix([col(i,j) for i,j in product(range(8),repeat=2)]).T
            U.append([list(v) for v in W.columnspace()])
        I=[];J=[]
        for k in range(3):
            q,p=(k+1)%3,(k+2)%3
            Y=Matrix([[a*b for a,b in product(g,h)] for g,h in product(U[q],U[p])])
            Z=Matrix([[a*b for a,b in product(t[q],t[p])] for t in T])
            s,r=Y.rank(),Z.rank();t=Y.col_join(Z).rank()
            I.append(dict(axis=k,inside_ambient_pair_rank=s,external_pair_rank=r,joined=t,intersection=s+r-t))
            A=Matrix(U[k]);R=A.rank()
            # A common factor may only exist when an exterior line lies in this marginal.
            F0=[j for j,t in enumerate(T) if A.col_join(Matrix([t[k]])).rank()==R]
            J.append(F0)
        row=dict(parameter=case['parameter'],pair_cross=I,external_term_indices_inside_marginals=J)
        O.append(row);print(row,flush=True)
    Path('audit_F_DPS201_integer_curve_no_cross_merger_result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':cmd()
