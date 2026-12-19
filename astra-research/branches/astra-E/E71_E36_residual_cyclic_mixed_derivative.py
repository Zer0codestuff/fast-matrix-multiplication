"""Corrected two-support mixed-derivative test for cyclic rank11 of E36 residual."""
from collections import defaultdict
from itertools import product,combinations,permutations
from pathlib import Path
from sympy import Matrix,ImmutableMatrix,zeros,eye,expand,symbols,groebner,sympify
from audit_E59_exact_lower import residual
from E63_E36_residual_cyclic_obstruction import B
import json
p=Path(__file__).resolve().parent
def run():
 N=residual();T=[Matrix([[sympify(str(u))for u in r]for r in V.tolist()])for V in N]
 W={}
 for I in combinations(range(7),3):
    W[I]=sum((-1)**sum(u[i]>u[j] for i,j in combinations(range(3),2))*T[u[0]][u[1],u[2]]for u in permutations(I))
 Z=Matrix(B(W));assert Z.rank()==2
 ex=Matrix([-1,1,2,0,0,0,0]);ey=Matrix([0,0,0,0,0,1,-1]);assert Z==81*(ex*ey.T+ey*ex.T)
 results=[]
 for xi,zi in [(ex,ey),(ey,ex)]:
    beta=Matrix([[int(j==next(i for i,v in enumerate(xi)if v))for j in range(7)]])/next(v for v in xi if v)
    E=Matrix.hstack(xi,*beta.nullspace());D=E.inv();P=D[1:,:]
    al=[D[:,j]for j in range(7)]
    F=defaultdict(int)
    for (i,j,k),v in W.items():
       if not v:continue
       for a,b,c in combinations(range(7),3):
          F[a,b,c]+=v*Matrix([[D[h,s]for s in (i,j,k)]for h in (a,b,c)]).det()
    def entry(a,b,c):
       return 0 if len(set((a,b,c)))!=3 else (-1)**(int(bool(a>b))+int(bool(a>c))+int(bool(b>c)))*F[tuple(sorted((a,b,c)))]
    S=Matrix([[entry(i+1,j+1,k+1)for j,k in combinations(range(6),2)]for i in range(6)]);assert S.rank()==3
    Z0=P*zi; B0=Matrix.hstack(Z0,*S.columnspace()).columnspace();assert len(B0)==3
    _,U,V=B0
    M=Matrix(6,6,lambda i,j:entry(0,i+1,j+1))
    wedge=lambda u,v:u*v.T-v*u.T
    z,s,t=symbols('z s t')
    ZZ=Matrix.hstack(*B0,eye(6)).columnspace();P0=Matrix.hstack(*ZZ);C=P0.inv()*(M+s*wedge(Z0,U)+t*wedge(Z0,V)+z*wedge(U,V))*P0.inv().T
    # Rank 4 implies zero Pfaffian over this six-dimensional quotient.
    pf=sum((-1)**i*C[0,i]*sum((-1)**j*C[ind[0],ind[j]]*C[*tuple(k for k in ind if k not in (ind[0],ind[j]))]for j in range(1,4))
           for i in range(1,6)for ind in [tuple(k for k in range(1,6)if k!=i)])
    from sympy import solve
    eq=expand(pf);sol=solve(eq,z);assert len(sol)==1 and not (sol[0].free_symbols&{s,t})
    C0=(P0*C.subs({z:sol[0],s:0,t:0})*P0.T).applyfunc(expand);assert C0.rank()==4
    K0=Matrix.hstack(Z0,*C0.columnspace()).columnspace();assert len(K0)==4
    E0=Matrix.hstack(*K0,U,V);assert E0.det()
    M=E0.inv()*C0*E0.inv().T
    q=E0*Matrix([0,*list(M[0,1:])]);rest=C0-wedge(Z0,q);a,b=rest.columnspace()
    G0=Matrix.hstack(Z0,q+s*U+t*V,a,b,U,V);assert expand(G0.det())==Matrix.hstack(Z0,q,a,b,U,V).det()!=0
    f=[G0.inv()[j,:].T for j in (4,5)];g=Matrix.hstack(*B0).T.nullspace();assert len(f)==2 and len(g)==3
    def sym(a,b):
       A=(a.T*P).T;B=(b.T*P).T
       X=zeros(7,1)
       for i,j,k in product(range(7),repeat=3):
          X[k]+=A[i]*B[j]*(T[i][j,k]+T[i][k,j]+T[j][i,k]+T[j][k,i]+T[k][i,j]+T[k][j,i])
       return (P*X).applyfunc(expand)
    H=Matrix.hstack(*(sym(a,b)for a,b in product(f,g)));M0=set()
    for I,J in product(combinations(range(6),3),repeat=2):
       v=expand(H.extract(I,J).det())
       if v:M0.add(v)
    G=groebner(sorted(M0,key=str),s,t)if M0 else []
    print('shared line',list(xi),'ann K',[list(v)for v in f],'mixed generic rank',H.rank(),'basis',G,flush=True)
    results.append(dict(shared_line=list(map(int,xi)),pfaffian=str(eq),normal_K=[[str(z)for z in q]for q in f],normal_W=[[str(z)for z in q]for q in g],derivative=[[str(z)for z in row]for row in H.tolist()],groebner=[str(x)for x in G],excluded=list(G)==[1]))
 (p/'E71-E36-cyclic-mixed-derivative-exact.json').write_text(json.dumps(results,indent=2)+'\n')
if __name__=='__main__':run()
