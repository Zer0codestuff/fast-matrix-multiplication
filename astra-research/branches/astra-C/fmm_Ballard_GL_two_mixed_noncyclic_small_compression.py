"""Look for exact 3->2 or 4->3 compressions in transformed mixed-GL2 formulas."""
import sys,argparse,math,json
from pathlib import Path
from itertools import product,combinations,permutations
from sympy import Matrix,diag,zeros,simplify
import numpy as np
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--radius',type=int,default=3)
P.add_argument('--max-size',type=int,default=4);P.add_argument('--with-flips',type=int,default=0)
a=P.parse_args()
sys.argv=[__file__,'--out',a.out]
from fmm_Ballard_GL_two_mixed_family import create,flip,contacts,terms,key,norm,M
prime=65521
IDS={k:np.asarray(list(combinations(range(23),k))) for k in (3,4)}
PP={k:list(permutations(range(k))) for k in IDS}
def small_chart(T,k):
 J=IDS[k];remaining=np.ones(len(J),dtype=bool)
 for m in range(3):
    V=T[:,m,:]%prime
    G=(V@V.T)%prime
    H=G[J[:,:,None],J[:,None,:]]
    d=np.zeros(len(J),dtype=np.int64)
    for p in PP[k]:
        f=np.ones(len(J),dtype=np.int64)
        for i,j in enumerate(p):f=f*H[:,i,j]%prime
        if sum(p[i]>p[j] for i,j in combinations(range(k),2))%2:d-=f
        else:d+=f
    remaining&=(d%prime)==0
    if not np.any(remaining):return []
 return J[remaining]
def factor_matrix(F,cols=None):
 if cols is None:cols=list(F.rref()[1])
 R=F[:,cols];rows=list(R.T.rref()[1]);P0=R[rows,:].inv()*F[rows,:]
 assert R*P0==F
 return R,P0
def compressed(T,J):
 N=[factor_matrix(Matrix(T[J,m].tolist()).T) for m in range(3)]
 B=[q[0] for q in N];U=[q[1] for q in N]
 return B,U
def invertible(S,n):
 for w in product((0,-1,1,2),repeat=len(S)):
    if not any(w):continue
    M=sum((a*q for a,q in zip(w,S)),start=zeros(n))
    if M.det()!=0:return M
def diag_slices(S,m):
 G=invertible(S,m)
 if G is None:return
 TT=[A*G.inv() for A in S]
 for A,B in combinations(TT,2):
    if A*B!=B*A:return
 for q in product((0,1,-1,2),repeat=len(S)):
    if not any(q):continue
    D=sum((a*b for a,b in zip(TT,q)),start=zeros(m))
    if len(D.charpoly().as_poly().sqf_part().all_coeffs())!=m+1:continue
    EV=D.eigenvects()
    V=Matrix.hstack(*[N[0] for x,y,N in EV])
    if V.cols!=m:continue
    W=V.inv()*G
    U=Matrix([[simplify(y) for y in (V.inv()*N*V).diagonal()] for N in TT])
    return U,V,W.T
def det_hyperplane(S):
 C=Matrix([list(M) for M in S]).T;assert C.rank()==3
 H=Matrix(2,2,list(C.T.nullspace()[0]))
 A=[];B=[];W=zeros(4,0)
 for t in (None,0,1,-1,2,-2,3,-3):
    x=Matrix([0,1] if t is None else [1,t]);z=H.T*x
    for y in (Matrix([z[1],-z[0]]),) if any(z) else (Matrix([1,0]),Matrix([0,1])):
        v=Matrix(list(x*y.T))
        if W.row_join(v).rank()>W.cols:
            A.append(x);B.append(y);W=W.row_join(v)
    if W.cols==3:
        U=W.gauss_jordan_solve(C)[0].T
        return U,Matrix.hstack(*A),Matrix.hstack(*B)
def recover(T,J,k):
 B,U=compressed(T,J);dims=tuple(x.rows for x in U);found=None
 for m in range(3):
    A,C,D=[U[(m+i)%3] for i in range(3)]
    H=[C*diag(*A.row(i))*D.T for i in range(A.rows)]
    if dims[m]==1:
        V,W=factor_matrix(H[0]);Q=W.T
        found=(m,Matrix([[1]*V.cols]),V,Q)
    elif C.rows==D.rows==k-1:
        F=diag_slices(H,k-1)
        if F is not None:found=(m,*F)
    elif tuple(sorted(dims))==(2,2,3) and dims[m]==3 and k==4:
        F=det_hyperplane(H)
        if F is not None:found=(m,*F)
    if found is not None:break
 if found is None:return dims,None
 m,*W=found
 W=W[-m:]+W[:-m] if m else W
 for p,q,r in product(*(range(d) for d in dims)):
    L=sum(U[0][p,i]*U[1][q,i]*U[2][r,i] for i in range(k))
    R=sum(W[0][p,i]*W[1][q,i]*W[2][r,i] for i in range(W[0].cols))
    assert simplify(L-R)==0
 return dims,[b*u for b,u in zip(B,W)]
def search(T,coordinates):
 for k in range(3,a.max_size+1):
    for J in small_chart(T,k):
        dims,F=recover(T,J,k);hist[(k,dims)]+=1
        if F is None:continue
        X=[z.tolist() for i,z in enumerate(T) if i not in J]
        X.extend([[list(A.col(i)) for A in F] for i in range(F[0].cols)])
        assert len(X)<23
        print('EXACT',len(X),coordinates,J,dims,flush=True)
        Path(a.out).write_text(json.dumps(dict(rank=len(X),operations=coordinates,subset=J.tolist(),
            replacement=[f.tolist() for f in F],factors=X),default=str,indent=2))
        sys.exit(0)
O=[];cnt=0;hist=collections.Counter() if False else __import__('collections').Counter()

seen=set()
O=json.loads(Path('C-FMM-270-Ballard-mixed-noncyclic-maximal-seeds.json').read_text())
for x in O:
    T=np.asarray(x['terms'],dtype=np.int64);D=contacts(T)
    kk=key(T)
    if kk not in seen:
        seen.add(kk);search(T,[x['parameters']]);cnt+=1
    if a.with_flips:
      for i,j,h in D:
       for p,q in product(range(-a.with_flips,a.with_flips+1),repeat=2):
        if p==q==0:continue
        T2=flip(T,i,j,h,p,q)
        if T2 is None:continue
        m=key(T2)
        if m in seen:continue
        seen.add(m);search(T2,[x['parameters'],i,j,h,p,q]);cnt+=1
    print('checked',cnt,flush=True)
Path(a.out).write_text(json.dumps(dict(exact=False,tested=cnt,small_supports={str(x):v for x,v in hist.items()}),indent=2))
print('tested',cnt,hist,flush=True)
