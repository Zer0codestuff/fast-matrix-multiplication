"""Checked four-character independence and exact adjacent clean-polar coordinates."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact

def norm(v):
    assert v.rows==1
    return v/next(x for x in v if x)

def main():
    H=json.loads(Path('FMM-A1540-all-three-fixed-L-quotients-rank13-result.json').read_text())
    J=json.loads(Path('FMM-A1552-all-exterior-parameters-sharp-ratio-cones-result.json').read_text())
    T=exact();T.pop((9,9,9));R=[]
    for O,D in zip(H,J):
        h=O['axis'];a,b=(h+1)%3,(h+2)%3;Q=O['source']
        M=[sp.Matrix(9,9,lambda i,j:T.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))for k in range(9)]
        N=sum((x*M[i]for i,x in enumerate(Q['reference'])),sp.zeros(9));B=sp.Matrix(O['flags_basis']).applyfunc(sp.Rational)
        B0=B.inv();C0=N.inv()*B;Z=[B0*W*C0 for W in M[:8]]
        i,j=D['native_corner'][0][:2];r1,r2=sorted(D['remaining_rows'],key=lambda x:bool(B0[x,8]))
        A=sp.Matrix([[W[k,k]for W in Z]for k in (i,j,r1,r2)]);E0=A.rref()[0]
        assert A.rank()==4
        assert B0[i,8]==B0[r1,8]==C0[8,j]==0 and B0[r2,8]!=0
        Q0=[]
        for r in (r1,r2):
            U=norm(B0[r,:])
            C=sp.Matrix(9,9,lambda i,j:sum(U[k]*T.get(tuple((k if g==a else i if g==(a+1)%3 else j)for g in range(3)),0)for k in range(9)))
            assert C.rank()==1
            Q0.append(list(map(str,U)))
        R.append(dict(axis=h,neighbor=a,exceptional_4space=[[str(x)for x in q]for q in E0.tolist()],clean_polars=Q0,
                      additional_neighbor_polar=list(map(str,norm(B0[i,:]))),other_axis=b,other_polar=list(map(str,norm(C0[:,j].T)))))
    with Path('FMM-A1556-adjacent-clean-polar-variation-certificate.json').open('x')as file:json.dump(R,file,indent=2)
    print(R,flush=True)
if __name__=='__main__':main()
