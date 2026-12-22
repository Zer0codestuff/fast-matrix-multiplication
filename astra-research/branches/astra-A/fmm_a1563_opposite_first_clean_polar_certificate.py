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
        i,j,_=D['native_corner'][0];s1,s2=sorted(D['remaining_cols'],key=lambda x:bool(C0[8,x]))
        A=sp.Matrix([[W[k,k]for W in Z]for k in (i,j,s1,s2)]);E0=A.rref()[0]
        assert A.rank()==4
        assert B0[i,8]==C0[8,s1]==C0[8,j]==0 and C0[8,s2]!=0
        U=norm(C0[:,s1].T)
        C=sp.Matrix(9,9,lambda i,j:sum(U[k]*T.get(tuple((k if g==b else i if g==(b+1)%3 else j)for g in range(3)),0)for k in range(9)))
        assert C.rank()==1
        R.append(dict(axis=h,neighbor=b,exceptional_4space=[[str(x)for x in q]for q in E0.tolist()],first_clean_polar=list(map(str,U))))
    with Path('FMM-A1563-opposite-first-clean-polar-certificate.json').open('x')as file:json.dump(R,file,indent=2)
    print(R,flush=True)
if __name__=='__main__':main()
