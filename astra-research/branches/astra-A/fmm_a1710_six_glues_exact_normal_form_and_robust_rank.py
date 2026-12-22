"""Find rational product-preserving gauges to the exact E model on all six supports,
and verify the affine rank-four obstruction both by paired rows and minors.
"""
from pathlib import Path
import itertools as it,json
import sympy as sp
def matrix(w):
    f=dict(w);return sp.Matrix([sp.Rational(f.get(i,0))for i in range(36)])
def solve(V,u):
    M=sp.Matrix.hstack(*V)
    q,t=M.gauss_jordan_solve(u);assert not t
    return list(q)
def verify_symbolic():
    x,p,q,a,w,z,t,u=sp.symbols('x p q a w z t u')
    Y0=sp.Matrix([[1,1,0],[0,0,0],[0,0,0]])
    Y1=sp.Matrix([[1,0,0],[0,-1,-1],[0,1,1]])
    Y2=sp.Matrix([[0,0,0],[0,0,1],[0,0,0]])
    Y3=sp.Matrix([[-1,0,0],[-1,0,0],[1,0,0]])
    Y=[Y0,Y1,Y2,Y3]
    R=sp.Matrix.vstack(*(V[:2,[0,2]].reshape(1,4)for V in Y))
    f=sp.Matrix([-1,1,1,0])
    assert R.rank()==3 and R.T*f==sp.zeros(4,1)
    N=-Y0+Y1+Y2
    assert N==sp.Matrix([[0,-1,0],[0,-1,0],[0,1,1]])
    assert N[2,2] and N[1,1]  # corrections restricted to C=l or B=b cannot change both.
    K=x*Y0+p*Y1+q*Y2+(x*w+p*z+q*t)*sp.eye(3)[:,2]*sp.eye(3)[:,1].T
    exact=sp.groebner([K.extract(R,C).det().subs(p,1)for R in it.combinations(range(3),2)for C in it.combinations(range(3),2)],x,q,w,z,t)
    assert list(exact)==[1]  # rank-one family misses p on the A/a quotient.
    J=sp.Matrix.vstack(*(V.reshape(1,9)for V in (Y0,Y1,Y2,sp.eye(3)[:,2]*sp.eye(3)[:,1].T)))
    assert J.rank()==4  # any additions at (b,l) preserve all three output slices.
    return dict(projected_flatten=3,kernel=list(f),blocking_entry_after_B='-1',blocking_entry_after_C='1',rank1_requires_p_zero=True)
def main():
 G=json.loads(Path('FMM-A1457-full-r153-core-variant-0.json').read_text())['formula']
 S=[[matrix(w)for w in X]for X in G]
 E=json.loads(Path('FMM-A1706-six-exceptions-projected-contact-and-walks-result.json').read_text())
 D=[sp.Matrix.hstack(*(X[h]for X in S[132:]))for h in range(3)]
 R=[]
 for e in E:
    I=e['I'];rank=[sp.Matrix.hstack(*(S[i][h]for i in I)).rank()for h in range(3)]
    A=rank.index(4);axes=[A,(A+1)%3,(A+2)%3]
    O=[[S[i][h]for i in I]for h in axes]
    X=[sp.Matrix.hstack(*D[h].columnspace())for h in axes]
    T=[sp.Matrix.hstack(*U.T.nullspace()).T for U in X]
    ma,mb,mc=O
    u,v=solve([mb[1],mb[0]],mb[2]);z=solve([T[1]*mb[3]],-u*T[1]*mb[1])[0]
    B=[-v,u,1,z]
    u,v=solve([mc[0],mc[3]],mc[1]);z=solve([T[2]*mc[2]],u*T[2]*mc[0])[0]
    C=[u,1,z,v]
    F=[1/(b*c)for b,c in zip(B,C)];assert all(B)and all(C)and all(F)
    X0,P0,M0,Q0=[k*x for k,x in zip(F,ma)]
    y,yp,ym,z=[k*x for k,x in zip(B,mb)]
    cl,cp,c,d=[k*x for k,x in zip(C,mc)]
    a=P0+M0;b=yp+z;l=cl-c
    assert ym==b-z-y and cp==c+l+d
    assert [sp.Matrix.hstack(*Y).rank()for Y in ([X0,P0,Q0,a],[y,z,b],[c,l,d])]==[4,3,3]
    assert all(U*v==sp.zeros(23,1)for U,v in zip(T,(a,b,l)))
    assert [Y.row_join(sp.Matrix.hstack(*W)).rank() for Y,W in zip(X,O)]==[16,15,15]
    print(I,axes,[[str(v)for v in z]for z in (F,B,C)],flush=True)
    R.append(dict(I=I,axes=axes,scales=[[str(v)for v in z]for z in (F,B,C)]))
 with Path('FMM-A1710-six-glues-exact-normal-form-and-robust-rank-result.json').open('x')as file:json.dump(dict(gauges=R,symbolic={k:[str(v)for v in z]if isinstance(z,list)else z for k,z in verify_symbolic().items()}),file,indent=2)
if __name__=='__main__':main()
