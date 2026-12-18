"""Pure 16-per-triple bulk tensor = one zero-block trace + low-rank edge rebates."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,permutations,combinations
from pathlib import Path
from math import comb
import json,sys
from sympy import Matrix
from verify_abstract_triangle_packet_ranks import abstract
HERE=Path(__file__).resolve().parent
E=((0,1),(1,2),(2,0));V=list(product(range(4),repeat=3))


def expand_summands(k):
    I=list((b,u,v) for b in range(4) for u,v in permutations(range(k),2));T=defaultdict(F)
    for w,A in abstract(k):
        for (i,u),(j,v),(h,z) in product(*A):T[I[i],I[j],I[h]]+=w*u*v*z
    return {k:v for k,v in T.items() if v}

def color(T,t):
    return {p:q for p in V if (q:=T.get(tuple((b,*E[i]) for b,i in zip(p,t)),0))}

def tr2():
    return {(2*i+j,2*j+k,2*k+i):(-1)**(i+j+k) for i,j,k in product(range(2),repeat=3)}

def correction7(Q):
    # Span both outgoing/incoming neighbor contributions for each repeated phase.
    U=[];choix=[]
    for block in (((0,1),(0,2)),((2,3),(1,3))):
        row,col=block
        for i in row:U.append({(i,j):1 for j in col});choix.append((row,col,'row',i))
        U.append({(i,col[0]):1 for i in row});choix.append((row,col,'col',col[0]))
    hypotheses=[]
    for q in Q[:2]:
        M=Matrix([[f.get((a,b),0) for f in U] for a,b in product(range(4),repeat=2)])
        W=Matrix([[q.get((a,b,c),0) for c in range(4)] for a,b in product(range(4),repeat=2)])
        assert M.rank()==6
        X,par=M.gauss_jordan_solve(W);assert X.rows==6 and not par.rows
        hypotheses.append([[int(z) for z in v] for v in X.tolist()])
    return U,choix,hypotheses

def colspace_same(U,Q):
    g=[(a,b,c) for a,b,c in product(range(4),repeat=3)];cols=[];lab=[]
    for rot in range(3):
        for i,C in enumerate(U):
            for k in range(4):
                cols.append([int(p[(rot+2)%3]==k)*C.get((p[rot],p[(rot+1)%3]),0) for p in g]);lab.append((rot,i,k))
    M=Matrix(cols).T;y=Matrix([Q.get(k,0) for k in g]);r=M.rank();r0=M.row_join(y).rank()
    if r0==r:
        Z,X=M.gauss_jordan_solve(y);z=[v.subs({q:0 for q in X}) for v in Z];assert M*Matrix(z)==y
        return dict(rank=r,augmented_rank=r0,extra_rank1_pairs=0,coefficients=[[k,str(v)] for k,v in zip(lab,z) if v])
    for k,j in product(range(3),range(16)):
        rot=k;a,b=divmod(j,4);W=Matrix([[int(p[rot]==a and p[(rot+1)%3]==b and p[(rot+2)%3]==c) for c in range(4)] for p in g]);S=M.row_join(W)
        if S.row_join(y).rank()!=S.rank():continue
        Z,X=S.gauss_jordan_solve(y);z=[v.subs({q:0 for q in X}) for v in Z];assert S*Matrix(z)==y
        return dict(rank=r,augmented_rank=r0,extra_rank1_pairs=1,extra=[rot,a,b],coefficients=[[k,str(v)] for k,v in zip(lab+[(rot,len(U),c) for c in range(4)],z) if v])
    raise ArithmeticError('requires two extra same-edge pair products')

def expanded_formula(m,Sense,Q):
    V=tuple(range(m));T=defaultdict(F)
    for a,b,c in permutations(V,3):
        e=((a,b),(b,c),(c,a))
        for p,q in Sense.items():T[tuple((x,*y) for x,y in zip(p,e))]+=q
        # Any two consecutive phase positions may use the same directed edge.
        for e0,cc in ((e[1],Q[0]),(e[2],Q[1])):
            for p,q in cc.items():
                u=((p[0],*e[0]),(p[1],*e[0]),(p[2],*e0))
                for i in range(3):T[u[i:]+u[:i]]+=q
        for p,q in Q[2].items():T[tuple((x,*e[0]) for x in p)]+=q
    return {k:v for k,v in T.items() if v}

def run():
    T=expand_summands(3);assert color(T,(0,1,2))==tr2() and not color(T,(0,2,1))
    Q=[color(T,t) for t in ((0,0,1),(0,0,2),(0,0,0))];U,chosen,H=correction7(Q);ref=colspace_same(U,Q[2]);print('rebate',ref,flush=True)
    R=[]
    for m in range(3,8):
        S=expand_summands(m);T=expanded_formula(m,tr2(),Q);assert S==T,(m,len(S),len(T),(S.keys()^T.keys()))
        R.append(dict(vertices=m,nonzero_coefficients=len(T)));print(R[-1],flush=True)
    q=18+ref['extra_rank1_pairs'];R0=lambda m:(m**3+9*m*m+17*m+12)//3
    T0=lambda m:7*R0(m)+q*m*(m-1)
    x=next(m for m in range(6,400,2) if T0(m)<16*comb(m,3));print('upper bound',q,x,T0(x),16*comb(x,3),flush=True)
    (HERE/'E33-bulk-trace-expansion.json').write_text(json.dumps(dict(nonlocal_M2_coefficients=[(k,v) for k,v in tr2().items()],repeated_color_patterns=[[(k,str(v)) for k,v in w.items()] for w in Q],
      repeated_pair_templates=chosen,two_rebate_output_matrices=H,same_edge_representation=ref,rank_rebate_per_directed_edge=q,coefficient_replay=R,first_even_m_with_standard_lita_improvement=x,
      bound_at_first_even=T0(x),old_triangle_rank_at_first_even=16*comb(x,3)),indent=2)+'\n')
if __name__=='__main__':run()
