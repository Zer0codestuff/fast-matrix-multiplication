"""Recognize sparse ambient tangents as rational actions on a fixed partial sum."""
from pathlib import Path
from itertools import product
from flint import fmpq_mat
import sys,time,json
from reconstruct_DPS48_full_tangent import get_data
def solve(A,D):
    r=len(A);n=len(A[0]);m=len(D[0])
    R,k=fmpq_mat([x+y for x,y in zip(A,D,strict=True)]).rref()
    H=[next(i for i in range(n+m)if R[j,i])for j in range(k)]
    if any(i>=n for i in H):return None
    K=fmpq_mat(n,m)
    for j,i in enumerate(H):
        for a in range(m):K[i,a]=R[j,n+a]
    assert fmpq_mat(A)*K==fmpq_mat(D)
    return K.transpose(),k

def gauge_solve(F,K,L,lock=None):
    n=len(L);N=3*256+2*n;A=[]
    for a,r in product(range(3),range(n)):
        i=L[r];C=F[a][i]
        for j in range(16):
            X=[0]*(N+1)
            for k,v in enumerate(C):X[256*a+16*j+k]=v
            if a<2:X[768+2*r+a]=C[j]
            else:X[768+2*r]=X[768+2*r+1]=-C[j]
            X[-1]=K[a][i][j]
            A.append(X)
    if lock is not None:
        for i in range(256*lock,256*(lock+1)):
            v=[0]*(N+1);v[i]=1;A.append(v)
    R,k=fmpq_mat(A).rref();H=[next(i for i in range(N+1)if R[j,i])for j in range(k)]
    if N in H:return None
    V=[0]*N
    for j,i in enumerate(H):V[i]=R[j,N]
    return [fmpq_mat([V[256*a+16*j:256*a+16*j+16]for j in range(16)])for a in range(3)],k

def profile(X):
    v=X;r=[v.rank()]
    for _ in range(4):v=v*X;r.append(v.rank())
    # flint native charpoly coefficients if available
    return dict(powers=r,charpoly=str(X.charpoly()))
def run(name):
    F,D=get_data(name);J=json.loads(Path(f'DPS48-FULL-TANGENT-{name}-EXACT-QUOTIENT.json').read_bytes());L0=json.loads(Path(f'DPS48-FULL-TANGENT-{name}-SPARSE-SCOUT.json').read_bytes())
    V=[]
    for a in J['vectors']:
        U=[0]*2304
        for i,v in a:U[i]=int(v)
        V.append(U)
    R=[];tt=time.monotonic()
    for q in L0['top']:
        if not q['changed_frozen']:continue
        X=[int(v)for v in q['coords']];W=[sum(a*v for a,v in zip(X,x,strict=True))for x in zip(*V,strict=True)]
        K=[[W[(a*48+r)*16:(a*48+r)*16+16]for r in range(48)]for a in range(3)]
        L=[i for i in range(48)if any(any(K[a][i])for a in range(3))];assert len(L)==q['changed']
        G=[solve([F[a][r]for r in L],[K[a][r]for r in L])for a in range(3)]
        C=dict(ray=q['coords'],terms=L,plain=[None if x is None else dict(rank=x[1],**profile(x[0]))for x in G])
        if not all(G):
            Z=gauge_solve(F,K,L);C['gauge']=None if Z is None else dict(rank=Z[1],operators=[profile(Q)for Q in Z[0]])
        R.append(C);print(C,'seconds',time.monotonic()-tt,flush=True)
    Path(f'DPS48-PARTIAL-STABILIZER-{name}.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1])
