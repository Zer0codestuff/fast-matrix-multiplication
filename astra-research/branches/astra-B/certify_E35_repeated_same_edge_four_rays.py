"""One exact WW same-edge rank modulo six fixed E33 receiver pairs."""
from itertools import product
from pathlib import Path
from sympy import Matrix
import json
from certify_E35_opposite_biflag_VWW import lift,mode,sides,Q
def run():
    V0=[4,4,4];P,_,_=mode(2);T=Matrix.zeros(64,1);cols=[];labels=[]
    for (j,k,c),z in Q['same_edge_representation']['coefficients']:
        R=[None]*3;R[j],R[(j+1)%3]=sides(P,j,k);R[(j+2)%3]=P[(j+2)%3][c];T+=int(z)*lift(R,V0)
    for a in range(3):
        for x,y,g in (({0:1,1:1},{0:1,2:1},6+(8-a)%3),({2:1,3:1},{1:1,3:1},(0-a)%3)):
            for k in range(4):
                R=[None]*3;R[a],R[(a+1)%3],R[(a+2)%3]=x,y,{k:1};cols.append(lift(R,V0));labels.append((a,g,k))
    B=Matrix.hstack(*cols);assert B.rank()==24 and B.row_join(T).rank()==25;U=[]
    V=({0:1,3:-1},{1:1,2:-1})
    for Q0 in product(range(2),repeat=3):
        if sum(Q0)%2:continue
        R=[V[q]for q in Q0];M=lift(R,V0);X,p=B.gauss_jordan_solve(T-M);assert not p and B*X+M==T
        K=dict(colours=Q0,factors=R,adjustments=[(j,g,k,str(s))for (j,g,k),s in zip(labels,X,strict=True)if s])
        U.append(K)
    H=json.loads(Path('B-E35-BIFLAG-WW-ONE-PRODUCT-EXACT-GROEBNER.json').read_bytes());A=[x for x in H['charts']if not x['ideal_unit']]
    assert {(q['a_pivot'],q['b_pivot'])for q in A}=={(i,j)for i,j,k in (v['colours']for v in U)}
    assert all(len(q['basis'])==4+sum(3-q[k]for k in ('a_pivot','b_pivot'))for q in A)
    J=dict(coefficient_rows=64,receiver_rank=24,augmented_rank=25,number_of_products=1,exact_quotient_rays=U,uniqueness_charts=H['checked'],scope='pure same-edge tensor over Q/C modulo six fixed ordinary paired receiver subspaces; four normalized rank-one representatives, not arbitrary receiver choice or whole tensor rank')
    Path('B-E35-E33-SAME-EDGE-FOUR-RAYS.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k!='exact_quotient_rays'},flush=True)
if __name__=='__main__':run()
