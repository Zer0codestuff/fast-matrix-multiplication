"""One/two triangular colour legs: independent exact coefficient/slices and price."""
from fractions import Fraction as F
from random import Random
from itertools import permutations,product
from pathlib import Path
import json
from certify_E35_opposite_biflag_VWW import prepare
from E33_bulk_trace_evaluator import pinned

def test(Nt,K):
    rr=Random(1392119+Nt);res=[]
    # G columns u,v. For the signed-row matrix M, G^-1 M G =
    # [[D, -Y1], [D+S, -S+Y3]] when v=(0,-1).
    def M(X,a,i,j):
        y0,y1,y2,y3=(X[a][k][i][j]for k in range(4))
        return y0+y1,-y1,y0+y1+y2+y3,-y2
    # Verified above directly: G=[(1,1),(0,-1)] and G^-1=G.
    # G^-1 M G's bottom-right is -(Y1+Y3)=-Q only if use v=(1,0).
    # In the present v=(0,-1) chart bottom-right is -Y1-Y3.
    def M(X,a,i,j):
        y0,y1,y2,y3=(X[a][k][i][j]for k in range(4))
        return y0+y1,-y1,y0+y1+y2+y3,-y1-y3
    labels=tuple((a,b,c)for a,b,c in product(range(2),repeat=3)if not any((a0,b0)==(1,0)for a0,b0 in ((a,b),(b,c),(c,a))[:Nt]))
    assert len(labels)=={1:6,2:4,3:2}[Nt],labels
    for n in range(3,8):
        for i0 in range(3):
            X=[[[[F(rr.randrange(-7,8),rr.randrange(1,11))if i!=j else F(0)for j in range(n)]for i in range(n)]for _ in range(3 if a<Nt else 4)]for a in range(3)]
            for a in range(Nt):X[a].append([[-sum(X[a][k][i][j]for k in range(3))for j in range(n)]for i in range(n)])
            core=sum(M(X,0,i,j)[2*a+b]*M(X,1,j,j0)[2*b+c]*M(X,2,j0,i)[2*c+a]for a,b,c in labels for i,j,j0 in permutations(range(n),3))
            q=F(0)
            for i,j in permutations(range(n),2):
                U=tuple(k for k in range(n)if k not in (i,j))
                def v(a,p,e,f):return sum(u*X[a][k][e][f]for k,u in p.items())
                for a,x,y,g,o,h,s in K:
                    b,c=(a+1)%3,(a+2)%3
                    q+=v(a,x,i,j)*v(b,y,i,j)*(sum(v(c,o,j,k)+v(c,h,k,i)for k in U)+len(U)*v(c,s,i,j))
            assert pinned(X)==core+q,(Nt,n,i0,pinned(X),core+q)
        res.append(dict(n=n,exact_dense_Q=3))
    return labels,res
def run():
    U=[]
    for Nt,K0 in ((2,4),(1,5)):
        T,r=prepare(K0);labels,res=test(Nt,T);J=dict(triangular_phases=Nt,colour_core_indices=labels,pairspan=r,new_products_per_arc=sum(g is None for a,x,y,g,o,h,s in T),updated_receivers=sum(g is not None for a,x,y,g,o,h,s in T),coefficients=T,tests=res,scope='initial phases preserving u; compare rectangular grouping of the six/four surviving colour triples; new dyads priced separately')
        U.append(J);print({k:v for k,v in J.items()if k!='coefficients'},flush=True)
    Path('B-E35-ONEBLOCK-PARTIAL-TRIANGULAR-BULK-EXACT.json').write_text(json.dumps(U,indent=2,default=str)+'\n')
if __name__=='__main__':run()
