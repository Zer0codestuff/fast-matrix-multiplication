"""Exact obstruction to a cyclic ≤11 decomposition of the E36 7³ residual."""
from collections import defaultdict
from itertools import product,combinations,permutations
from pathlib import Path
from flint import fmpq,fmpq_mat
import json
from audit_E59_exact_lower import kernel,residual
from E63_E36_residual_cyclic_obstruction import B
p=Path(__file__).resolve().parent
def run():
 N=residual();W={}
 for I in combinations(range(7),3):
    W[I]=sum((-1)**sum(u[i]>u[j] for i,j in combinations(range(3),2))*N[u[0]][u[1],u[2]]for u in permutations(I))
 Z=fmpq_mat(B(W))
 ex=(-1,1,2,0,0,0,0);ey=(0,0,0,0,0,1,-1)
 assert Z.rank()==2 and Z==fmpq_mat([[81*(ex[i]*ey[j]+ey[i]*ex[j])for j in range(7)]for i in range(7)])
 J=[]
 for u in (ex,ey):
    P=kernel(fmpq_mat([u]));assert P.ncols()==6
    def T(i,j,k):return sum(P[a,i]*P[b,j]*P[c,k]*N[a][b,c]for a,b,c in product(range(7),repeat=3))
    V={(i,j,k):T(i,j,k)for i,j,k in product(range(6),repeat=3)}
    S=fmpq_mat([[(0 if i in (j,k)else (-1)**(int(i>j)+int(i>k))*sum((-1)**sum(w[a]>w[b]for a,b in combinations(range(3),2))*V[w]for w in permutations((i,j,k))))for j,k in combinations(range(6),2)]for i in range(6)])
    assert S.rank()==3,(u,S.rank())
    K=kernel(S.transpose());assert K.ncols()==3
    from sympy import Matrix,gcd_list,symbols,Poly
    E0=[]
    for d in range(3):
       q=[K[i,d]for i in range(6)]
       E=fmpq_mat([[sum(q[i]*(V[i,j,k]+V[i,k,j]+V[j,i,k]+V[j,k,i]+V[k,i,j]+V[k,j,i])for i in range(6))for k in range(6)]for j in range(6)])
       if fmpq_mat([[str(z)for z in q.entries()]for q in E0+[E]]).rank()>len(E0):E0.append(E)
    print('shared line',u,'derivative dims',len(E0),'basis ranks',[q.rank()for q in E0],flush=True)
    no=False;gcd0=''
    if len(E0)>2 or any(E.rank()>2 for E in E0):no=True
    if len(E0)==2 and not no:
        t=symbols('t');M=Matrix(E0[0].tolist())+t*Matrix(E0[1].tolist())
        Z=[M[i,k]*M[j,l]-M[i,l]*M[j,k]for(i,j),(k,l)in product(combinations(range(6),2),repeat=2)]
        gcd0=gcd_list(Z);print('rank-one minors gcd',gcd0,flush=True)
        no=E0[1].rank()>1 and Poly(gcd0,t).degree()==0
    J.append(dict(shared_line=u,exterior_quotient_rank=3,quotient_map=[[str(t)for t in q]for q in P.tolist()],excluded=no,gcd=str(gcd0),derivative_dimension=len(E0),derivatives=[[[str(t)for t in q]for q in E.tolist()]for E in E0]))
 (p/'E64-E36-residual-cyclic-rank12-exact.json').write_text(json.dumps(J,indent=2)+'\n')
 print([(x['shared_line'],x['excluded'])for x in J],flush=True)
if __name__=='__main__':run()
