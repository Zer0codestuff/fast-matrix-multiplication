"""Small exact independent fixtures for F497 determinant and F500 derivative."""
from flint import fmpq as Q,fmpq_poly as P,fmpq_mat as M
from itertools import product
from F353_orly74_nonlinear_arc_all_rational_endpoints import det
from F40_cross_group_rank_substitution import cols,rows,ys,null
import json

A=M([[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]])
B=M([[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]])
W=M([[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]).transpose()
U=cols(A,[0,2]);V=cols(A,[1,3]);B0=cols(B,[0,1]);B1=cols(B,[2,3])
D=lambda x:M(x.nrows(),x.nrows(),[x[i,0]if i==j else 0 for i,j in product(range(x.nrows()),repeat=2)])
concat=lambda a,b:M([X+Y for X,Y in zip(a.tolist(),b.tolist(),strict=True)])
R0=M([[U[g,i]*B0[g,j]for i,j in product(range(2),repeat=2)]for g in range(7)])
R1=M([[V[g,i]*B1[g,j]for i,j in product(range(2),repeat=2)]for g in range(7)])
R2=M([[U[g,i]*B1[g,j]for i,j in product(range(2),repeat=2)]for g in range(7)])
R3=M([[V[g,i]*B0[g,j]for i,j in product(range(2),repeat=2)]for g in range(7)])
assert W*R0==W*R1==M([[int(i==j)for j in range(4)]for i in range(4)])and not any((W*R2).entries()) and not any((W*R3).entries())
# At a fixed generic contracted parameter, the generic pivot line is all P1.
t=Q(2);L=U+t*V;P0=B1-t*B0
Q1=M([[L[r,i]*P0[r,j]for i,j in product(range(2),repeat=2)]for r in range(7)])
K=null(W);assert K.ncols()==Q1.rank()==3
KK=rows(K,ys(K.transpose())).inv();KI=ys(K.transpose())
repr=lambda M0: KK*rows(M0,KI)
G={}
for r,VV in enumerate(L.tolist()):
 k=next(u for u in VV if u);G.setdefault(tuple(u/k for u in VV),[]).append(r)
results=[]
for lam,G0 in G.items():
 a=M(2,1,[-lam[1],lam[0]])
 d=M(2,1,[1,0]if lam[0]else [0,1])
 Da=D(L*a);Dd=D(L*d);Ea=D(V*a);Ed=D(V*d)
 T0=repr(Da*P0);T1=repr(Dd*P0);g0=repr(Da*B0-Ea*P0);g1=repr(Dd*B0-Ed*P0)
 A0=concat(T0,concat(M(3,2),T1));A1=concat(T1,concat(M(3,2),M(3,2)))
 Bx=concat(M(3,2),concat(T0,g0));By=concat(M(3,2),concat(T1,g1))
 Z=det([[P([x,y])for x,y in zip(X,Y,strict=True)]for X,Y in zip(A0.tolist()+Bx.tolist(),A1.tolist()+By.tolist(),strict=True)])
 assert Z
 order=next(i for i,w in enumerate(Z.coeffs())if w)
 UG=cols(W,G0);Uout=cols(W,[g for g in range(7)if g not in G0]);X=concat(UG,-Uout);E=null(X);Y=UG*rows(E,range(len(G0)))
 row=M([[a[i,0]*int(j==k)for k in range(2)]for i,j in product(range(2),repeat=2)])
 rr=concat(Y,row).rank()-2
 assert rr==order,(lam,G0,rr,order)
 results.append([list(map(str,lam)),G0,order,rr])
assert sum(o for _,_,o,_ in results)==4

# Common kernel as a rational function of t, solved independently at three
# exact values and via determinant formulas. Choose physical reference a0.
a=M(2,1,[1,3]);d=M(2,1,[0,1])
def conv(X,Y):return [[P([a,b])for a,b in zip(u,v,strict=True)]for u,v in zip(X.tolist(),Y.tolist(),strict=True)]
LP=conv(U,V);BP=conv(B1,-B0)
vp=lambda R,x:[sum((p*u for p,u in zip(z,x.entries(),strict=True)),P())for z in R]
da=vp(LP,a);dd=vp(LP,d);XI=ys(Q1.transpose())
# Solve [J_a | -D_d B_perp] on selected pivots, one-dimensional kernel.
Ac=[[da[i]*BP[i][j]for j in range(2)]+[-dd[i]*BP[i][j]for j in range(2)]for i in XI]
ker=[(-1)**j*det([[Z[k]for k in range(4)if k!=j]for Z in Ac])for j in range(4)]
assert any(ker)
assert all(not sum((da[i]*BP[i][j]*ker[j]-dd[i]*BP[i][j]*ker[j+2]for j in range(2)),P())for i in range(7))
N=[da[i]*sum((BP[i][j]*ker[j+2]for j in range(2)),P())for i in range(7)]
# κ=N/(lambda(a))². Using exact derivative rational at a good value.
X=Q(2);k=[w(X)/z(X)**2 for w,z in zip(N,da,strict=True)]
kd=[w.derivative()(X)/z(X)**2-2*w(X)*z.derivative()(X)/z(X)**3 for w,z in zip(N,da,strict=True)]
assert all(da[i](X)for i in range(7))
Lx=M([[v(X)for v in R]for R in LP])
S=M([[Lx[r,i]*Lx[r,j]for i,j in ((0,0),(0,1),(1,1))]for r in range(7)])
Uden=D(M(7,1,k))*S
Ud=D(M(7,1,kd))*S
assert not any((W*Uden).entries()) and Uden.rank()==3 and (W*Ud).rank()==3
out=dict(source='standard 7-term Strassen; exact tensor, independent local quotient determinants',polar_results=results,polar_degree=4,F500=dict(cross_kernel=3,symmetric_rank=3,derivative_output_rank=3))
open('F501-AUDIT-STRASSEN-POLAR-AND-DERIVATIVE.json','w').write(json.dumps(out,indent=2)+'\n')
print(out)
