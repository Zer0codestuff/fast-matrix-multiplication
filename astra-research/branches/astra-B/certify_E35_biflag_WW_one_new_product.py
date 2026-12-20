"""Exact projective rank-one feasibility modulo all six immutable WW receivers."""
from itertools import product
from pathlib import Path
from sympy import Matrix,groebner,symbols,QQ,Integer
import json,time
from certify_E35_opposite_biflag_VWW import lift,mode,sides,Q
D,P,S,Q0=[{i:1 for i in U}for U in ((0,1),(0,2),(2,3),(1,3))]
def run():
    t0=time.monotonic();L=mode(2)[0];T=Matrix.zeros(64,1);cols=[]
    for (a,k,c),z in Q['same_edge_representation']['coefficients']:
        R=[None]*3;R[a],R[(a+1)%3]=sides(L,a,k);R[(a+2)%3]=L[(a+2)%3][c];T+=int(z)*lift(R,(4,4,4))
    for a in range(3):
        for x,y in ((D,P),(S,Q0)):
            for j in range(4):
                V=[None]*3;V[a],V[(a+1)%3],V[(a+2)%3]=x,y,{j:1};cols.append(lift(V,(4,4,4)))
    C=Matrix.hstack(*cols);W=C.T.nullspace();assert len(W)==64-C.rank()
    x=symbols('a:4');y=symbols('b:4');z=symbols('c:4');X=product(x,y,z);U=tuple(v[0]*v[1]*v[2]for v in X);all_lib=[];eqs=[]
    Q1=[p.dot(T)for p in W]
    for i,j in product(range(4),repeat=2):
        X=dict.fromkeys(x[:i]+y[:j],0);X.update({x[i]:1,y[j]:1})
        U0=Matrix([p.subs(X)for p in U]);V=[W0.dot(U0)-t for W0,t in zip(W,Q1,strict=True)]
        V=[v for v in V if v!=0]
        A={i for p in V for i in p.free_symbols};G=groebner(V,*(q for q in (*x,*y,*z)if q in A),order='grevlex',domain=QQ)
        row=dict(a_pivot=i,b_pivot=j,rank_constraints=len(V),ideal_unit=G.contains(Integer(1)),basis=[str(t.as_expr())for t in G.polys],elapsed=time.monotonic()-t0)
        all_lib.append(row);eqs.append([str(z)for z in V]);print({k:v for k,v in row.items()if k!='basis'},flush=True)
    J=dict(receiver_rank=C.rank(),quotient_rows=len(W),checked=len(all_lib),all_infeasible=all(w['ideal_unit']for w in all_lib),charts=all_lib,working_equations=eqs,scope='one rank-one product plus arbitrary updates to the six fixed WW pair receivers; characteristic zero, not arbitrary receiver selection or cross-arc coefficients')
    Path('B-E35-BIFLAG-WW-ONE-PRODUCT-EXACT-GROEBNER.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('charts','working_equations')},flush=True)
if __name__=='__main__':run()
