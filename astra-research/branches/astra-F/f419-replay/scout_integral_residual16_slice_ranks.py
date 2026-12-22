from pathlib import Path
from itertools import product,combinations
from fractions import Fraction
from collections import Counter
import json,numpy as np
P=Path(__file__).parent
scope={'__file__':str(P/'scout_scaled_vertex_lattices_2adic_depth1.py')}
src=(P/'scout_scaled_vertex_lattices_2adic_depth1.py').read_text()
exec(src[:src.index('grand=')],scope)
Z=scope['Z'];val=scope['val']
def v(A,p):
    A=A.copy()%p;n=0;inds=[]
    for j in range(A.shape[1]):
        q=np.flatnonzero(A[n:,j])
        if not len(q):continue
        i=n+int(q[0]);A[[i,n]]=A[[n,i]]
        x=pow(int(A[n,j]),-1,p);A[n,:]=A[n,:]*x%p
        A[n+1:]=(A[n+1:]-A[n+1:,j:j+1]*A[n:n+1])%p
        n+=1;inds.append(j)
        if n==A.shape[0]:break
    return n,inds
def residual(L):
    e=max(sum(p for A,p in r)for r in L)
    T=np.zeros((16,16,16),dtype=np.int64)
    for R in L:
        u,v,w=[a.reshape(-1)for a,k in R];T+=(1<<(e-sum(k for a,k in R)))*np.einsum('i,j,k->ijk',u,v,w)
    assert not np.any(T%(2**e))
    return T//(2**e)
D={}
for q in [(-1,-1,-1),(-1,1,-1)]:
    L=[[val(m,tuple(map(Fraction,q)))for m in z]for z in Z]
    T=residual(L[32:])
    out=[]
    for p in (2,3,101):
        rec=[]
        for a in range(3):
            F=np.moveaxis(T,a,0)
            k,U=v(F.reshape(16,-1).T,p)
            A=F[U]
            cnt=Counter()
            if p==2:
                for t in product(range(2),repeat=k):
                    H=np.einsum('i,ijk->jk',np.array(t,dtype=np.int64),A)%2
                    cnt[v(H,2)[0]]+=1
            rec.append([k,cnt])
        out.append([p,rec])
    D[str(q)]=out
print(json.dumps(D,indent=2))
(P/'residual16_slice_ranks.json').write_text(json.dumps(D,indent=2)+'\n')

