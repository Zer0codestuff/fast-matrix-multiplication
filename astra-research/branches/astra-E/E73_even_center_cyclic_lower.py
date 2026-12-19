"""Cyclic lower-rank classification on the actual even square center packet."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import defaultdict
from sympy import Matrix,symbols,expand,groebner,sympify
import json
from E63_E36_residual_cyclic_obstruction import wedge
p=Path(__file__).resolve().parent
def run():
 J=json.load(open(p/'E68-even-boundary-and-center-packets-n34.json'))
 n=6;X=next(Q for Q in J if Q['kind']=='center')
 N=defaultdict(int)
 for Z in X['fac']:
    for R in product(*(tuple((i,sympify(x))for i,x in enumerate(V)if x!='0')for V in Z)):
       I=tuple(i for i,v in R);v=1
       for _,x in R:v*=x
       N[I]+=v
 W={}
 for I in combinations(range(n),3):
    W[I]=sum((-1)**sum(u[i]>u[j] for i,j in combinations(range(3),2))*N[u[0],u[1],u[2]]for u in permutations(I))
 Y=[wedge({(i,):1},W)for i in range(n)]
 M=Matrix([[Q.get(I,0)for Q in Y]for I in combinations(range(n),4)]);L=M.nullspace();assert len(L)==1
 z=L[0];U=Matrix.hstack(*Matrix([list(z)]).nullspace());Q=list(U.transpose().columnspace());assert len(Q)==5
 print('z',list(z),'quotient P',U,flush=True)
 V=defaultdict(int)
 for (a,b,c),w in N.items():
    if not w:continue
    for (i,u),(j,v),(k,q) in product(*(list(enumerate(U[h,:]))for h in (a,b,c))):
       V[i,j,k]+=w*u*v*q
 T=[Matrix(5,5,lambda i,j:V[k,i,j])for k in range(5)];assert all(V[I]==V[I[::-1]] for I in V)
 H=Matrix([[W[I]for I in W]for _ in range(1)])
 # Original support of the rank-four bivector dividing the alternating form by z:
 # choose any full coordinate basis E with z first, E^{-1} constructs quotient and interior.
 A=Matrix.hstack(z,*U.columnspace());assert A.det()
 G=A.inv();F=defaultdict(int)
 for I,w in W.items():
    if not w:continue
    for K in combinations(range(6),3):F[K]+=w*G.extract(K,I).det()
 B=Matrix(5,5,lambda i,j:0 if i==j else F[0,int(i)+1,int(j)+1]if i<j else -F[0,int(j)+1,int(i)+1]);assert B.rank()==4
 # Translate the unique annihilating covector from this quotient basis into the chosen U basis.
 K=Matrix.hstack(*B.nullspace());D=(U.transpose()*A[:,1:]).transpose();q=D.inv()*K
 A0=sum((q[i]*T[i]for i in range(5)),Matrix.zeros(5,5))
 print('two cycles + cubes criterion: derivative rank',A0.rank(),flush=True)
 # Centroid equations for a putative direct split of the symmetric 5-dimensional tensor.
 E=Matrix([[((1 if j==b else 0)*V[a,i,k]-(1 if i==b else 0)*V[j,a,k])for a,b in product(range(5),repeat=2)]for i,j,k in product(range(5),repeat=3)])
 print('centroid dim',25-E.rank(),flush=True)
 X=symbols('a:e1')if False else symbols('x0:5')
 S=sum((x*A for x,A in zip(X,T,strict=True)),Matrix.zeros(5,5));polys=[]
 for I,J in product(combinations(range(5),3),repeat=2):
    d=expand(S.extract(I,J).det())
    if d:polys.append(d)
 G0=groebner(polys,*X)
 print('rank<=2 Groebner',G0,flush=True)
 out=dict(z=list(map(str,z)),derivative_rank=A0.rank(),centroid=25-E.rank(),rank_2_groebner=[str(x)for x in G0])
 (p/'E73-even-center-cycle-quotient.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run()
