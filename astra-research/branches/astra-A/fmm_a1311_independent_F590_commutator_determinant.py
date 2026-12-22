"""Independent sanity/replay of F590 §2–3, not the weight histogram verifier."""
import itertools as it,json
from pathlib import Path
import sympy as s
def check_lift():
    A=s.diag(1,1,0,0);B=s.zeros(4);B[0,2]=B[1,3]=1
    assert A*B-B*A==B and B.rank()==2
    x=s.Matrix([*s.symbols('x0 x1'),0,0]);y=s.Matrix([*s.symbols('y0 y1'),0,0])
    r=s.Matrix([[0,0,*s.symbols('r2 r3')]]);q=s.Matrix([[0,0,*s.symbols('s2 s3')]])
    a,b=s.symbols('eta theta')
    P=A.row_join(x).col_join(r.row_join(s.Matrix([[a]])))
    N=B.row_join(y).col_join(q.row_join(s.Matrix([[b]])))
    H=P*N-N*P
    assert H[:4,:4]==B+x*q-y*r
    assert (H[:4,4:]-((1-a)*y+b*x)).applyfunc(s.expand)==s.zeros(4,1)
    assert H[4:,:4].subs({a:1,b:0})==q
    return True
def slices(keep,h):
    dims=[sorted({R[i]for R in keep})for i in range(3)]
    p=[{n:i for i,n in enumerate(D)}for D in dims];a,b=(h+1)%3,(h+2)%3
    T=s.zeros(len(dims[a]),len(dims[b]));z=s.symbols(f'z:{len(dims[h])}')
    for q in keep:T[p[a][q[a]],p[b][q[b]]]+=z[p[h][q[h]]]
    return [len(D)for D in dims],T
def check_tensor_and_residual():
    M=(0,2,3)
    T=sorted((2*i+j,2*j+k,2*k+i)for i,j,k in it.product(range(2),repeat=3))
    R=[]
    for n in (1,2,3):
        for D in it.combinations(range(3),n):
            keep=[X for X in T if all(X[h]!=M[h]for h in D)]
            row=dict(erase=D,monomials=len(keep))
            assert len(keep)=={1:6,2:4,3:2}[n]
            if n==2:
                Y=[slices(keep,h)for h in range(3)]
                assert all(P==[3,3,3]for P,U in Y)and any(U.det().expand()==0 for P,U in Y)
                row['singular_modes']=[h for h,(P,U)in enumerate(Y)if U.det().expand()==0]
            R.append(row)
    u,v,w,a,b,c,d,z=s.symbols('u v w a b c d X');x,y,z=s.symbols('x y z')
    # Build all six original coefficients by evaluating the tensor, not the reduced display.
    keep=[I for I in T if I[2]!=3];Y=s.zeros(4)
    C=[x,z,y]
    for i,j,k in keep:Y[i,j]+=C[k]
    E=s.Matrix([[u,1,v,w]])
    U=s.Matrix([a,b,c,1])
    Z=s.symbols('Z_x Z_y Z_z');Z0=sum(p*q for p,q in zip(Z,C))
    for j in range(4):Y[0,j]-=y*E[j]
    for i in range(4):Y[i,2]-=z*U[i]
    Y[0,2]-=Z0
    assert all(not Y[3,j] for j in range(4)) and all(not Y[i,1]for i in range(4))
    P=Y.extract([0,1,2],[0,2,3]);det=s.expand(P.det())
    assert s.rem(det,y,y)==s.rem(det,z,z)==0
    assert P.subs({y:0,z:0})==s.Matrix([[x,-Z[0]*x,0],[0,x,0],[0,0,0]])
    return R,dict(residual=str(P),determinant=str(s.factor(det)))
def main():
    H,S=check_tensor_and_residual()
    R=dict(lift=check_lift(),all_marker_subsets=H,residual=S)
    print(R,flush=True)
    with Path('FMM-A1311-independent-F590-commutator-determinant-result.json').open('x')as file:json.dump(R,file,indent=2);file.write('\n')
if __name__=='__main__':main()
