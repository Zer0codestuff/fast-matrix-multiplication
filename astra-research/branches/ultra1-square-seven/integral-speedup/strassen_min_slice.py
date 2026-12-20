#!/usr/bin/env python3
"""Check for a multiplicative full-support rank lower witness in Strassen."""
from speedup import H,K,src
from itertools import product,combinations
import sympy as sp,json
_,W,_=src('strassen')
run=[]
for a,b,c in [(0,1,2),(1,2,0),(2,0,1)]:
    A=sp.Matrix([[W[j][a].get(i,K.zero).as_expr()for j in range(len(W))]for i in range(4)])
    B=sp.Matrix([[W[j][b].get(i,K.zero).as_expr()for j in range(len(W))]for i in range(4)])
    U=list(range(len(W)))
    rA={tuple(J):A[:,J].rank()for v in range(len(W)+1)for J in combinations(U,v)}
    rB={tuple(J):B[:,J].rank()for v in range(len(W)+1)for J in combinations(U,v)}
    ans=None
    for v in range(3,0,-1):
        for I in combinations(U,v):
            Q=[i for i in U if i not in I]
            for w in product([0,1],repeat=len(Q)):
                L=tuple(a for a,w0 in zip(Q,w)if w0==0);R=tuple(a for a,w0 in zip(Q,w)if w0)
                if rA[tuple(sorted(L+I))]!=rA[L]+v or rB[tuple(sorted(R+I))]!=rB[R]+v:continue
                X0=sp.Matrix.hstack(*A[:,L].T.nullspace()).T
                Y0=sp.Matrix.hstack(*B[:,R].T.nullspace()).T
                X=X0[:,range(4)];Y=Y0[:,range(4)]
                X=(X*A[:,I]).inv()*X if X.rows==v else (X[:v,:]*A[:,I]).inv()*X[:v,:]
                Y=(Y*B[:,I]).inv()*Y if Y.rows==v else (Y[:v,:]*B[:,I]).inv()*Y[:v,:]
                assert X*A[:,L]==sp.zeros(v,len(L))and Y*B[:,R]==sp.zeros(v,len(R))
                assert X*A[:,I]==sp.eye(v)and Y*B[:,I]==sp.eye(v)
                assert all(x.q==1 for x in X)and all(x.q==1 for x in Y)
                ans=dict(orientation=[a,b,c],lower_rank=v,active=I,left_kills=L,right_kills=R,left=[[int(y)for y in x]for x in X.tolist()],right=[[int(y)for y in x]for x in Y.tolist()])
                assert v==2
                break
            if ans:break
        if ans:break
    print(ans,flush=True);run.append(ans)
(H/'strassen-minimum-slice-audit.json').write_text(json.dumps(run,separators=(',',':'))+'\n')
