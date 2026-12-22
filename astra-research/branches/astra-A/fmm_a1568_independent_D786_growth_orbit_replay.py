"""Reconstruct Strassen from standard output formulas; audit complex/asymmetric gauges."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp

def canon(a):
    t=next(x for x in a if x)
    return tuple(int(z/t)for z in a)

def main():
 E=lambda a,b,c,d:sp.Matrix([[a,b],[c,d]])
 # Standard M1..M7 factors in row-major, then transpose output for trace order.
 S=[
    [E(1,0,0,1),E(1,0,0,1),E(1,0,0,1)],
    [E(0,0,1,1),E(1,0,0,0),E(0,0,1,-1).T],
    [E(1,0,0,0),E(0,1,0,-1),E(0,1,0,1).T],
    [E(0,0,0,1),E(-1,0,1,0),E(1,0,1,0).T],
    [E(1,1,0,0),E(0,0,0,1),E(-1,1,0,0).T],
    [E(-1,0,1,0),E(1,1,0,0),E(0,0,0,1).T],
    [E(0,1,0,-1),E(0,0,1,1),E(1,0,0,0).T],
 ]
 J=E(0,-1,1,0);arm=[]
 out=co.Counter({(1,0):2,(0,1):2,(1,-1):2})
 inn=co.Counter(canon(J*sp.Matrix(k))for k in [(1,0),(0,1),(1,-1)]*2)
 d=[]
 for z in range(3):
    R=[];W=[]
    for A in S[1:]:
        U=A[z];i,j=next((i,j)for i,j in it.product(range(2),repeat=2)if U[i,j]);u=U[:,j];v=U[i,:].T/U[i,j]
        assert u*v.T==U and all(abs(x)in (0,1)for x in [*u,*v])
        R.append(canon(u));W.append(canon(v))
    assert co.Counter(R)==out and co.Counter(W)==inn
    arm.append([R,W])
 I=sp.I
 for name,G in [
      ('identity',[sp.eye(2)]*3),
      ('equilateral',[E(1,sp.Rational(1,2),0,sp.sqrt(3)/2)]*3),
      ('real_asym',[E(1,2,3,7),E(1,1,2,3),E(2,1,-1,1)]),
      ('complex_asym',[E(1,I,0,1),E(2,1+I,I,1),E(1,2*I,1-I,1)]),
      ('complex_same_gram',[(E(1,I,I,1)/sp.sqrt(2))*E(1,sp.Rational(1,2),0,sp.sqrt(3)/2),
                            E(I,0,0,1)*E(1,sp.Rational(1,2),0,sp.sqrt(3)/2),
                            E(0,2,2,0)*E(1,sp.Rational(1,2),0,sp.sqrt(3)/2)])]:
    assert all(U.det() for U in G)
    S1=[[(G[i]*F[i]*G[(i+1)%3].inv()).applyfunc(sp.simplify)for i in range(3)]for F in S]
    for i,j,k in it.product(range(4),repeat=3):
        q=sum(F[0][i]*F[1][j]*F[2][k]for F in S1)
        a,b=divmod(i,2);c,e=divmod(j,2);f,g=divmod(k,2)
        assert sp.simplify(q)==int(b==c and e==f and g==a)
    def norm2(A):return sp.simplify(sp.trace(A.conjugate().T*A))
    C=[sp.simplify(sp.prod(norm2(U)for U in Q))for Q in S1]
    rot=sp.simplify(sp.prod(C[1:]));rhs=sp.Integer(1)
    for G0 in G:
        rhs*=sp.prod(norm2(G0*sp.Matrix(v))for v in [(1,0),(0,1),(1,-1)])**4 / sp.simplify(G0.det()*sp.conjugate(G0.det()))**6
    assert sp.simplify(rot-rhs)==0
    if name in ('equilateral','complex_same_gram'):
        assert C==[8]+[sp.Rational(64,27)]*6
    if name=='identity':assert C==[8]+[4]*6
    d.append(dict(name=name,entries=64,normproducts_squared=list(map(str,C)),arm_product_squared=str(rot)))
 with Path('FMM-A1568-independent-D786-growth-orbit-replay-result.json').open('x')as file:json.dump(dict(incidence=arm,diagnostics=d),file,indent=2)
 print(d,flush=True)
if __name__=='__main__':main()
