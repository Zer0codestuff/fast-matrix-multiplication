"""Centred crown is quadratic-tensor algebra; test standard monogenic tape for full mixed slices."""
from sympy import symbols,Matrix,factor,groebner,QQ
from pathlib import Path
import json
p,b,c,d,z=symbols('p b c d z');la=p+2;D=(la-3)*(la+1)
# basis indexing bit0 alpha, bit1 beta, alpha²=-3, beta²=D
def prod(X,Y):
    V=[0]*4
    for i,x in enumerate(X):
        for j,y in enumerate(Y):
            k=i^j;h=i&j
            V[k]+=x*y*(-3 if h&1 else 1)*(D if h&2 else 1)
    return list(map(factor,V))
M=Matrix([[1,la-1],[0,2]]) # 1,beta in old color coeff basis, beta=2eta+la-1
G=[M.T*Q*M for Q in (Matrix([[la,-1],[-1,2]]),Matrix([[2,-1],[-1,la]]))]
def B(X,Y,k):
    return factor(sum(X[i]*Y[j]*(2 if i&1==0 else 6)*G[k][i>>1,j>>1]for i in range(4)for j in range(4)if (i^j)&1==0))
P=[[1,0,0,0],[0,b,c,d]];P.extend([prod(P[1],P[1])]);P.extend([prod(P[1],P[2])])
T=factor(Matrix.hstack(*map(Matrix,P)).det())
E=[factor(B(P[i],P[j],k)-B(P[r],P[s],k))for k in range(2)for i,j,r,s in ((0,2,1,1),(0,3,1,2),(1,3,2,2))]
print('cyclic determinant',T,flush=True)
print('six equations',list(map(str,E)),flush=True)
rows=[]
for name,base in [('generic',None),('dual',1),('p2',2)]:
    A=E if base is None else [x.subs(p,base)for x in E];TT=T if base is None else T.subs(p,base)
    V=groebner([*A,z*TT-1],z,d,c,b,domain=QQ.frac_field(p)if base is None else QQ)
    Z=[str(factor(x.as_expr()))for x in V.polys]
    print(name,Z,flush=True);rows.append(dict(case=name,basis=Z))
Path('B-E35-CROWN3-CENTERED-FIELD-HANKEL.json').write_text(json.dumps(dict(determinant=str(T),equations=list(map(str,E)),cases=rows,scope='monogenic basis interpolation for 7 centred products; both mixed slices must be Hankel; not all 7-term centred circuits'),indent=2)+'\n')
