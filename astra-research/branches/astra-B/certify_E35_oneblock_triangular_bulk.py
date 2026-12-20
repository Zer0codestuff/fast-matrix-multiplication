"""One literal A×B block forces both diagonal traces and exact same-arc rebates."""
from fractions import Fraction as F
from random import Random
from itertools import permutations,product
from pathlib import Path
import json
from certify_E35_opposite_biflag_VWW import prepare
from E33_bulk_trace_evaluator import pinned

def test(K,NN,trials):
    rr=Random(9926161+NN);res=[]
    for n in range(3,NN+1):
        for i0 in range(trials):
            X=[[[[F(rr.randrange(-7,8),rr.randrange(1,11))if i!=j else F(0)for j in range(n)]for i in range(n)]for _ in range(3)]for a in range(3)]
            for a in range(3):X[a].append([[-sum(X[a][k][i][j]for k in range(3))for j in range(n)]for i in range(n)])
            def eig(k,a,i,j):return X[a][0][i][j]+X[a][k][i][j]
            core=sum(eig(h,0,i,j)*eig(h,1,j,j0)*eig(h,2,j0,i)for h in (1,2)for i,j,j0 in permutations(range(n),3))
            q=F(0)
            for i,j in permutations(range(n),2):
                U=tuple(k for k in range(n)if k not in (i,j))
                def v(a,p,e,f):return sum(u*X[a][k][e][f]for k,u in p.items())
                for a,x,y,g,o,h,s in K:
                    b,c=(a+1)%3,(a+2)%3
                    q+=v(a,x,i,j)*v(b,y,i,j)*(sum(v(c,o,j,k)+v(c,h,k,i)for k in U)+len(U)*v(c,s,i,j))
            assert pinned(X)==core+q,(n,i0,pinned(X),core+q)
        res.append(dict(n=n,exact_dense_Q=trials))
    return res
def run():
    T,r=prepare(3);res=test(T,10,3);J=dict(pairspan=r,new_products_per_arc=sum(g is None for a,x,y,g,o,h,s in T),updated_receivers=sum(g is not None for a,x,y,g,o,h,s in T),coefficients=T,tests=res,scope='all phases preserve u, D+S=P+Q=0; two eigenvalue traces D,P of order m, augmented by exact repeated-arc rebates')
    Path('B-E35-ONEBLOCK-TRIANGULAR-BULK-EXACT.json').write_text(json.dumps(J,indent=2,default=str)+'\n');print({k:v for k,v in J.items()if k!='coefficients'},flush=True)
if __name__=='__main__':run()
