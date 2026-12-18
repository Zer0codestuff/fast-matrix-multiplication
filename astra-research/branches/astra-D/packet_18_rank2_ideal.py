"""Small determinantal ideal of rational rank-two secants in the B image."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json,sys
import numpy as np
import sympy as sp
from sympy.polys.rings import ring
from packet_18_saturated_segre_lifts import P,smith

def run(field='Q',subset=None):
    Z=P.ZZ; F=Z.transpose(1,2,0).reshape(Z.shape[1],-1)
    w,E,C=smith(F.T.tolist());n,m=Z.shape[2],Z.shape[0]
    A=np.asarray(E).reshape(len(w),n,m)
    R,*V=ring(','.join('x'+str(i) for i in range(len(w))),sp.QQ if field=='Q' else sp.GF(int(field)),'grevlex')
    M=[[sum((int(A[k,i,j])*V[k] for k in range(len(w))),R.zero) for j in range(m)] for i in range(n)]
    pol=set()
    for i,j,k in combinations(range(n),3):
        for a,b,c in combinations(range(m),3):
            p=M[i][a]*(M[j][b]*M[k][c]-M[j][c]*M[k][b])
            p-=M[i][b]*(M[j][a]*M[k][c]-M[j][c]*M[k][a])
            p+=M[i][c]*(M[j][a]*M[k][b]-M[j][b]*M[k][a])
            if p:pol.add(p.monic())
    pol=sorted(pol,key=lambda p:(len(p),p.leading_expv(),str(p)))
    print('start',field,len(pol),'subset',subset, flush=True)
    if subset:pol=pol[:subset]
    V0=[x.as_expr() for x in V]
    P0=sp.groebner([p.as_expr() for p in pol],*V0,domain=R.domain,order='grevlex',method='f5b')
    g=[]
    for p in P0.polys:g.append([str(p.as_expr()),str(sp.factor(p.as_expr()))])
    out=dict(field=field,minors=len(pol),GroebnerBasis=g)
    Path(f'packet_18_rank2_ideal_{field}_{subset}_result.json').write_text(json.dumps(out,indent=2)+'\n')
    print(Counter(p.total_degree() for p in P0.polys),flush=True)

if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else 'Q',int(sys.argv[2]) if len(sys.argv)>2 else None)
