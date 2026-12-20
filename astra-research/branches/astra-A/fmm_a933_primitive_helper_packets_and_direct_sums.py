"""Look for five-helper rank4; otherwise certify direct sums by small-rank additivity."""
import argparse,collections,itertools,json,random
from pathlib import Path
import sympy as sp
import flint
p=argparse.ArgumentParser();p.add_argument('--limit',type=int,default=395);a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
C=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
F=json.load(open('FMM-A930-rational-widthfive-exact-batch.json'))
H=sorted(F['open']+F['batch'],key=lambda x:x['helpers'])
n=len(O['u']);rng=random.Random(813915)
def T0(J):
    R=[];I=[];lift=[]
    for k in 'uvw':
        A=sp.Matrix([O[k][i]for i in J]);_,P=A.rref();I.append(P)
        B=sp.Matrix.hstack(*A.T.columnspace());Q=B[list(P),:]
        lift.append(B*Q.inv())
        R.append(A[:,list(P)].tolist())
    return R,I,lift
def ranks(J):
    L=[flint.fmpz_mat([O[k][i]for i in J]).rank()for k in 'uvw']
    return L
def mats(R,k):
    a,b=[i for i in range(3)if i!=k];u,v=len(R[a][0]),len(R[b][0])
    L=[]
    for i in range(len(R[k][0])):
        M=sp.zeros(u,v)
        for t in range(5):M+=R[k][t][i]*sp.Matrix(R[a][t])*sp.Matrix([R[b][t]])
        L.append(M)
    return L
def kosz3(M):
    Z=sp.zeros(M[0].rows,M[0].cols);A,B,C=M
    F=Z.row_join(-C).row_join(B).col_join(C.row_join(Z).row_join(-A)).col_join((-B).row_join(A).row_join(Z))
    return flint.fmpz_mat([[int(x)for x in r]for r in F.tolist()]).rank()
def eval_T(W):
    Y=collections.Counter()
    for Z in W:
        V=[[(i,x)for i,x in enumerate(v)if x]for v in Z]
        for (i,u),(j,v),(k,w) in itertools.product(*V):Y[i,j,k]+=u*v*w
    return {i:x for i,x in Y.items()if x}
def construct(J,R,M,W,k,M0,N0,Lift):
    X=N0.eigenvects()
    if not all(lam.is_Rational and len(B)==m for lam,m,B in X):return None
    S=sp.Matrix.hstack(*(v for lam,m,B in X for v in B))
    I=S.inv();Q=[I*A*S for A in M]
    if not all(A.is_diagonal()for A in Q):return None
    c,d=[i for i in range(3)if i!=k];v=[]
    for j in range(4):
        T=[None]*3;T[k]=sp.Matrix([A[j,j]for A in Q]);T[c]=M0*S[:,j];T[d]=I[j,:].T
        v.append(tuple(Lift[k]*T[k]for k in range(3)))
    truth={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
    W=[tuple(O[k][i]for k in 'uvw')for i in range(n)if i not in J]+v
    assert len(W)==312 and eval_T(W)==truth
    f=Path('FMM-A933-exact-Q312-five-helper-save.json')
    with f.open('x')as file:json.dump(dict(n=O['n'],m=len(W),**{s:[[str(x)for x in q]for q in W]for s,W in zip('uvw',zip(*W))}),file,separators=(',',':'));file.write('\n')
    return str(f)
out=[];w=None
for h in H[:a.limit]:
    J=h['helpers']
    d=ranks(J);sep=d==h['quotient_ranks'];certificate=None
    if max(d)>=5:certificate=dict(method='ordinary flattening')
    else:
        R,I,Lift=T0(J);zdim=[len(x[0])for x in R]
        assert zdim==d
        for k in range(3):
            M=mats(R,k);u,v=M[0].shape
            if len(M)>=3:
                for j in itertools.combinations(range(len(M)),3):
                    r=kosz3([M[i]for i in j])
                    if r>=9:certificate=dict(method='Koszul',axis=k,selected=j,rank=r);break
            if certificate:break
            if (u,v)!=(4,4):continue
            N=None
            for z in [[1]*len(M),*[list(z)for z in itertools.product(range(2),repeat=len(M))],
                       *[[rng.randrange(-2,3)for _ in M]for r in range(12)]]:
                X=sum((c*m for c,m in zip(z,M)),sp.zeros(4))
                if X.det():N=X;break
            if N is None:
                z=sp.symbols('z:'+str(len(M)));X=sum((c*m for c,m in zip(z,M)),sp.zeros(4))
                P=sp.Poly(X.det(),*z)
                if P.is_zero:
                    certificate=dict(method='no invertible slice',axis=k);break
                continue
            Q=[N.inv()*A for A in M]
            kn=next(((i,j)for i,j in itertools.combinations(range(len(Q)),2)if any(Q[i]*Q[j]-Q[j]*Q[i])),None)
            if kn:
                certificate=dict(method='noncommuting normalized slices',axis=k,normalizing=z,chosen=kn);break
            for A in Q+[sum(Q,sp.zeros(4))]+[sum((rng.randrange(-2,3)*m for m in Q),sp.zeros(4))for x in range(5)]:
                w=construct(J,R,M,W=None,k=k,M0=N,N0=A,Lift=Lift)
                if w:break
            if w:break
    out.append(dict(helpers=J,modal_dims=d,independent=sep,certificate=certificate,combined_closed=bool(sep and certificate)))
    if w:print('VERIFIED',w,flush=True);break
stats=collections.Counter((o['independent'],bool(o['certificate']))for o in out)
print('checked',len(out),'stats',dict(stats),'witness',w,flush=True)
for t in out:
    if t['certificate']is None:print('helper rank unknown',t['helpers'],t['modal_dims'],flush=True)
with Path('FMM-A933-primitive-helper-packets-and-direct-sums.json').open('x')as file:
    json.dump(dict(results=out,witness=w),file,indent=2,default=str);file.write('\n')
