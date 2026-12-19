"""Exact kernel-line and tetrahedral template replay for the Ballard Cartan decomposition."""
import argparse,json
from itertools import product
from pathlib import Path
from sympy import Matrix
from fmm_ballard_c4_involution import base
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    _,R,_,_=base()
    F=Matrix([[int(x) for x in M.ravel()] for q in R[11:15] for M in q]).T
    assert F.shape==(9,12) and F.rank()==8
    K=Matrix.hstack(*F.nullspace())
    assert K.shape==(12,4)
    pu=[K[3*i:3*i+3,:] for i in range(4)]
    assert all(p.rank()==3 for p in pu)
    S=Matrix.hstack(*(p.nullspace()[0] for p in pu))
    assert S.det()!=0
    Q=K*S
    A=[];w=[]
    for i in range(4):
        I=[j for j in range(4) if j!=i]
        Z=F[:,3*i:3*i+3]*Q[3*i:3*i+3,I]
        assert Z.rank()==3
        assert Q[3*i:3*i+3,i]==Matrix.zeros(3,1)
        w.append(str(1/Q[3*i:3*i+3,I].det()))
        A.append({j:Z[:,I.index(j)] for j in I})
    for j in range(4):
        Z=[A[i][j] for i in range(4) if i!=j]
        assert sum(Z,Matrix.zeros(9,1))==Matrix.zeros(9,1)
        assert Matrix.hstack(*Z).rank()==2
    assert Matrix.hstack(*(A[min(set(range(4))-{j})][j] for j in range(4))).rank()==4
    V=Matrix.hstack(*(x for row in A for x in row.values()))
    assert V.rank()==8
    Path(a.out).write_text(json.dumps(dict(source='https://arxiv.org/abs/1801.00843v1',dimensions=[8,4,4],
        kernel_line_basis=[[str(x) for x in r] for r in S.tolist()],kernel_line_determinant=str(S.det()),
        wedge_scales=w,column_groups=[{j:list(map(str,x)) for j,x in row.items()} for row in A]),indent=2))
    print('four kernel lines independent, tetrahedral relations and scales verified exactly',w)
