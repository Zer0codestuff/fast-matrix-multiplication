"""Price same-mask guillotine controls on logical mask classes, with exact routing."""
from pathlib import Path
from collections import Counter
from itertools import product,combinations_with_replacement
from functools import lru_cache
import sys,json,time

HERE=Path(__file__).parent
PTH=(HERE/'../astra-E/F05-BROAD-UNGROUPED-TABLE-cap96.txt',HERE/'../astra-D/audit_E_F12_homogeneous_cap96.txt')
@lru_cache(None)
def tables():
    K=list(combinations_with_replacement(range(1,97),3))
    V=[list(map(int,p.read_text().split()))for p in PTH]
    assert all(len(W)==len(K) for W in V)
    return {D:min(W[j]for W in V)for j,D in enumerate(K)}
def run(d,s):
    n=2*d
    I=(tuple(range(s-1)),(s-1,),tuple(range(s,2*s)),tuple(range(2*s,n)))
    J=(tuple(range(s-1)),tuple(range(s-1,n)))
    K=(tuple(range(s)),tuple(range(s,n+1)))
    G=(I,J,K);Q=tables()
    # Masked A = I0/I1 x J0, masked C=K0 x I0/I2.
    def active(i,j,k):return not ((i in (0,1) and j==0) or (i in (0,2) and k==0))
    def subset(W):
        for s in range(1,1<<(len(W)-1)):
            a=tuple(j for i,j in enumerate(W)if (s>>i)&1)
            b=tuple(j for j in W if j not in a)
            yield a,b
    @lru_cache(None)
    def opt(X):
        V=[T for T in product(*X)if active(*T)]
        if not V:return 0,()
        Y=tuple(tuple(sorted({T[i]for T in V}))for i in range(3))
        if Y!=X:return opt(Y)
        D=tuple(sum(len(G[i][j])for j in Y[i])for i in range(3))
        r=Q[tuple(sorted(D))];A=(dict(rank=r,shape=D,classes=Y),)
        for i,W in enumerate(X):
            for aa,bb in subset(W):
                q,TA=opt(X[:i]+(aa,)+X[i+1:]); z,TB=opt(X[:i]+(bb,)+X[i+1:])
                if q+z<r:r,A=q+z,TA+TB
        return r,A
    X=tuple(tuple(i for i,W in enumerate(V)if W)for V in G);r,A=opt(X)
    cover=Counter()
    for B in A:
        I0,J0,K0=[tuple(i for j in W for i in G[k][j])for k,W in enumerate(B['classes'])]
        B.update(coordinates=(I0,J0,K0))
        for U in product(*B['classes']):
            if active(*U):cover[U]+=1
    assert cover==Counter({W:1 for W in product(*X) if active(*W)})
    return dict(shape=(n,n,n+1),d=d,s=s,rank=r,leaves=A,formula_r2_stock_plus_one_minus=2*s*(3*s-3)-5+2*(s*(s-1)*(s-2)//6))

if __name__=='__main__':
    A=[]
    for D in (range(4,33) if len(sys.argv)==1 else [int(sys.argv[1])]):
       for S in (range(3,D+1) if len(sys.argv)<3 else [int(sys.argv[2])]):
          B=run(D,S);A.append(B)
          # The mask-only reference is certified only in listed actual trials.
          fixtures={(6,4):1099,(7,5):1575,(8,3):2353,(8,4):2311,(8,5):2251,(8,6):2171,(8,7):2069,(8,8):1934,(12,11):5825}
          if (D,S)in fixtures:
              B['exact_odd']=fixtures[D,S];B['odd_advantage']=B['rank']-B['exact_odd'];print(D,S,B['rank'],B['exact_odd'],[W['shape'] for W in B['leaves']],flush=True)
    tag='d'+str(sys.argv[1])+('-s'+str(sys.argv[2]) if len(sys.argv)>2 else '') if len(sys.argv)>1 else 'd4-32'
    Path(f'B-E35-TRIANGLE-STAR-MASK-CUT-CLASS-CONTROLS-{tag}.json').write_text(json.dumps(dict(prices=[str(p.relative_to(HERE)) for p in PTH],scope='guillotine splits on each of four I, two J, two K exact coordinate equivalence classes; leaves may ignore holes and use pinned broad matrix multiplication prices, coordinate exact coverage certified; not an unrestricted optimum',cases=A),indent=2)+'\n')
