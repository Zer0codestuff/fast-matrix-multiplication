"""Prove no genuine four-support circuit on a rank-one addition in these HK seeds."""
import argparse,glob,json
from itertools import combinations
from pathlib import Path
from sympy import Matrix,expand,Poly,symbols,QQ
from fmm_involution_hk_circuit import dense_source
p=symbols('a,b,c')
def go(path):
    A,Y,C,_=dense_source(path);result=[]
    for T in combinations(range(11),3):
        U,V=(Matrix(X[list(T)].T.tolist()) for X in (A,C))
        I,J=U.T.rref()[1],V.T.rref()[1];u,v=len(I),len(J)
        x=dict(terms=list(T),ranks=[u,v])
        if u+v>4:x['excluded_by']='Sylvester'
        else:
            assert (u,v)==(2,2)
            P,Q=(U.extract(I,range(3)),V.extract(J,range(3)))
            d=Poly(expand((P*Matrix.diag(*p)*Q.T).det()),p,domain=QQ)
            assert len(d.terms())==1 and d.terms()[0][1]
            x.update(excluded_by='nonzero monomial',matrix_rows=[list(I),list(J)],minor=str(d.as_expr()))
        result.append(x)
    return dict(src=Path(path).name,triples=result)
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    paths=sorted(glob.glob('../../../.local/ref/FastMatrixMultiplication/schemes/**/2x2x3_m11*.json',recursive=True))
    out=[go(f) for f in paths]
    Path(a.out).write_text(json.dumps(out,indent=2));print('checked',sum(len(r['triples']) for r in out))
