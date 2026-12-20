"""Seven-product exact Q witness for the fully centred weighted six-cycle."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import json
from sympy import Matrix

def poly_mul(a,b):
    v=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y
    return v
def run(p):
    la=p+2;D=(p-1)*(p+3)
    # alpha²=-3, beta²=D; alpha=2omega−1, beta=2eta+lambda−1
    def mul(X,Y):
        V=[F(0)]*4
        for i,x in enumerate(X):
            for j,y in enumerate(Y):
                k=i^j;h=i&j
                V[k]+=x*y*(-3 if h&1 else 1)*(D if h&2 else 1)
        return V
    def tau(X):
        return sum(a*b for a,b in zip(X,[0,-2*la,0,-2*(la*(la-1)-2)],strict=True))
    e=[[F(int(i==j))for j in range(4)]for i in range(4)]
    w=[[F(1),0,0,0],[F(1,2),F(1,2),0,0],[F(-(la-1),2),0,F(1,2),0],[-F(la-1,4),-F(la-1,4),F(1,4),F(1,4)]]
    x=[0,1,1,0];P=[e[0]]
    for _ in range(7):P.append(mul(P[-1],x))
    Q=Matrix.hstack(*map(Matrix,P[:4]));assert Q.det()!=0,p
    Q0=[tuple(F(u)for u in (Q.inv()*Matrix(v)))for v in w]
    A=[]
    for r in range(-3,4):
        L=[F(1)]
        for t in range(-3,4):
            if t!=r:L=poly_mul(L,[-F(t,r-t),F(1,r-t)])
        F0=[sum(v*r**k for k,v in enumerate(q))for q in Q0]
        Z=[sum(L[k]*P[k][i]for k in range(7))for i in range(4)]
        F1=[tau(mul(Z,v))for v in w]
        A.append((F0,F0,F1))
    # Coefficients from the independent centred coordinates u0,u1,v0,v1.
    U=[(F(1),0,0,0),(0,F(1),0,0),(-F(1),-F(1),0,0)]
    V=[(0,0,F(1),0),(0,0,0,F(1)),(0,0,-F(1),-F(1))]
    old=[(1,tuple(a+b for a,b in zip(U[i],V[j],strict=True)))for i,j in product(range(3),repeat=2)if i!=j]
    old.extend((p,R)for R in U+V)
    for i,j,k in product(range(4),repeat=3):
        q=sum(F0[i]*F1[j]*F2[k]for F0,F1,F2 in A)
        r=sum(w*Z[i]*Z[j]*Z[k]for w,Z in old)
        assert q==r,(p,i,j,k,q,r)
    return dict(p=p,center_dimension=4,products=len(A),verified_coefficients=64,theta_minimal_polynomial=f'(t²+3−{D})²+12·{D}',primitive_basis_determinant=str(Q.det()),terms=[[[str(x)for x in r]for r in R]for R in A],scope='exact Q only for centred component under a0+a1+a2=b0+b1+b2=0')
if __name__=='__main__':
    U=[run(p)for p in (1,2,3,4,6,9,24,25,96)]
    Path('B-E35-CROWN3-CENTERED-FIELD-SEVEN.json').write_text(json.dumps(U,indent=2)+'\n')
    print([(a['p'],a['products'],a['primitive_basis_determinant'])for a in U],flush=True)
