"""Why standard tensor-power Strassen cannot absorb the trace rebate by one-leg shifts."""
from itertools import combinations,product
from pathlib import Path
from time import perf_counter
from sympy import Matrix,groebner,symbols,QQ
import json
HERE=Path(__file__).resolve().parent
A=[(1,0,0,1),(0,0,1,1),(1,0,0,0),(0,0,0,1),(1,1,0,0),(-1,0,1,0),(0,1,0,-1)]
B=[(1,0,0,1),(1,0,0,0),(0,1,0,-1),(-1,0,1,0),(0,0,0,1),(1,1,0,0),(0,0,1,1)]
C=[(1,0,0,1),(0,1,0,-1),(0,0,1,1),(1,1,0,0),(-1,0,1,0),(0,0,0,1),(1,0,0,0)]

def check():
    start=perf_counter();X=[A,B,C];out=[]
    for i in range(3):
        u,v=X[i],X[(i+1)%3];W=[Matrix(a)*Matrix(b).T for a,b in zip(u,v)];Z=Matrix.hstack(*(Matrix(list(w)) for w in W));assert Z.rank()==7
        proj=[W[k].extract((1,2),(1,2)) for k in range(7)];assert all(not W0[0,0] and not W0[1,1] for W0 in proj)
        O=[list(M) for M in proj];assert Matrix(O).rank()==2
        Z0=Matrix.hstack(*(Matrix(list(Matrix(2,2,a)*Matrix(2,2,b))) for a,b in zip(u,v)));assert Z0.rank()==4;B0=Z0.nullspace();assert len(B0)==3;g=symbols('a:3');L=sum((s*V for s,V in zip(g,B0)),Matrix.zeros(7,1));Q=sum((L[k]*W[k] for k in range(7)),Matrix.zeros(4,4));
        G=groebner([Q.extract(a,b).det() for a in combinations(range(4),2) for b in combinations(range(4),2)],*g,domain=QQ);assert {v.as_expr() for v in G.polys}=={g[a]*g[b] for a in range(3) for b in range(a,3)}
        S=symbols('x:7');V=sum((S[k]*W[k] for k in range(7)),Matrix.zeros(4,4));EQ=[V.extract(a,b).det() for a in combinations(range(4),2) for b in combinations(range(4),2)];charts=[]
        for p in range(7):
            X0={x:0 for x in S[:p]};X0[S[p]]=1;w=S[p+1:]
            P=[q.subs(X0) for q in EQ];
            if w:
                R=groebner(P,*w,domain=QQ);assert R.is_zero_dimensional or list(R)==[1];r=[str(q) for q in R];
            else:r=[str(q) for q in P if q]
            charts.append(r)
        rec=dict(pair=[i,(i+1)%3],offdiag_projection_basis_rank=2,zero_on_same_directed_offdiag=True,physically_zero_product_rankone_not_present=True,homogeneous_kernel_minors_basis=list(map(str,G)),rankone_projective_charts=charts)
        out.append(rec);print(rec,'seconds',round(perf_counter()-start,1),flush=True)
    (HERE/'E33-Strassen-pair-support-barrier.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':check()
