"""Read-only certificate replay using a separately coded rational linear solve."""
from pathlib import Path
from itertools import product,combinations
import json
from flint import fmpq,fmpq_mat
P=Path(__file__).resolve().parent
def cols(A):return A.ncols()
def rows(A):return A.nrows()
def kernel(A):
 R,r=A.rref();D=[next(j for j in range(cols(A))if R[i,j])for i in range(r)]
 ids=[j for j in range(cols(A))if j not in D];K=fmpq_mat(cols(A),len(ids))
 for k,j in enumerate(ids):
    K[j,k]=1
    for i,h in enumerate(D):K[h,k]=-R[i,j]
 return K
def solve(row_constraints,rhs):
    n=len(row_constraints[0]);m=len(rhs[0]);R,q=fmpq_mat([a+b for a,b in zip(row_constraints,rhs,strict=True)]).rref();assert q==n
    assert all(R[i,j]==int(i==j)for i,j in product(range(n),repeat=2))
    return fmpq_mat([[R[i,n+j]for j in range(m)]for i in range(n)])
def residual():
 A=[
 ({3:1},{2:1},{5:1}),
 ({0:1,4:-1},{6:1},{2:1}),
 ({4:1},{0:-1,1:1,2:1},{0:1,1:-1,6:1}),
 ({1:1,3:-1},{0:1,1:-1,5:1},{0:-1,1:1,2:1})]
 T=[[[0]*7 for _ in range(7)]for _ in range(7)]
 for V in A:
    for s in range(3):
       for (i,u),(j,v),(k,w)in product(*(q.items()for q in V[s:]+V[:s])):T[i][j][k]+=u*v*w
 return [fmpq_mat(x)for x in T]
def projected_maps(N,ns):
    Z=kernel(fmpq_mat(N));n=7
    V=[fmpq_mat([[Z[j*n+i,k]for k in range(cols(Z))]for i in range(n)])for j in ns]
    norms=[kernel(U.transpose()).transpose()for U in V]
    R,r=fmpq_mat([list(h)for U in norms for h in U.tolist()]).rref();R=fmpq_mat(R.tolist()[:r])
    A=[R*U for U in V];L=fmpq_mat([q for h in A for q in h.tolist()]);assert L.rank()==1
    j=next(j for j in range(cols(L))if any(L[i,j]for i in range(rows(L))))
    return R,[fmpq_mat([[U[i,j]]for i in range(rows(U))])for U in A]
def vector_values(E,G):
    J=[];F=[];n=len(G);q=cols(G[0]);r=rows(E[0,1])
    for(i,j),W in E.items():
       for h in range(q):
          U=[fmpq(0)]*n;U[j]=G[i][0,h];U[i]=-G[j][0,h];J.append(U)
          F.append([W[l,h]for l in range(r)])
    X=solve(J,F);X=[fmpq_mat([[X[i,j]]for j in range(r)])for i in range(n)]
    assert all(Y==X[j]*G[i]-X[i]*G[j]for(i,j),Y in E.items())
    return X
def run():
 J=json.load(open(P/'E59-E36-rank35-exact-finite-slice-certificate.json'));T=residual();hits=[]
 def A(v):return sum((a*w for a,w in zip(T,v,strict=True)),fmpq_mat(7,7))
 for rec in J['witnesses']:
    I=rec['I'];x=rec['node'];assert I==[a+(x**i if i else 0)for i,a in enumerate(J['R0'])]and I[0]
    Q=A(I);assert Q.det()==fmpq(rec['identity_slice_det'])
    V=Q.inv();M=[x*V for x in T]
    def comm(x,y):
       U=sum((a*w for a,w in zip(M,x,strict=True)),fmpq_mat(7,7));W=sum((a*w for a,w in zip(M,y,strict=True)),fmpq_mat(7,7));return U*W-W*U
    C0=[[I[j]if k==i else 0 for j in range(7)for k in range(7)]for i in range(7)];D0=[x.copy()for x in C0]
    for a,b,(useL,useR)in rec['tests']:
       S=comm(a,b);L=kernel(S.transpose());R=kernel(S);assert cols(L)==cols(R)==1
       for u,sl,sr in zip((a,b),useL,useR,strict=True):
          if sl:C0.append([x*L[i,0]for x in u for i in range(7)])
          if sr:D0.append([x*R[i,0]for x in u for i in range(7)])
    g=list(range(1,7));L,F=projected_maps(C0,g);R,G0=projected_maps(D0,g);G=[q.transpose()for q in G0]
    W={(i,j):M[g[i]]*M[g[j]]-M[g[j]]*M[g[i]]for i,j in combinations(range(6),2)}
    rho=fmpq(rec['rho']);assert rho
    assert any(F[j]*G[i]!=F[i]*G[j]for i,j in W)
    assert all(L*S*R.transpose()==rho*(F[j]*G[i]-F[i]*G[j])for(i,j),S in W.items())
    X=vector_values({q:S*R.transpose()for q,S in W.items()},G)
    Y0=vector_values({q:-(L*S).transpose()for q,S in W.items()},[q.transpose()for q in F]);Y=[q.transpose()for q in Y0]
    u=fmpq_mat([rec['u']]);v=fmpq_mat([rec['v']]).transpose();E=fmpq_mat(6,6)
    for (i,j),S in W.items():
       z=(u*(S-(X[j]*Y[i]-X[i]*Y[j])/rho)*v)[0,0];E[i,j]=z;E[j,i]=-z
    vals=E.det();assert vals and vals==fmpq(rec['det'])
    hits.append(x)
 assert len(set(hits))==len(hits)==61
 print('61 exact Schur-skew nonzero determinants independently replayed. residual lower≥11, original packet≥35.')
if __name__=='__main__':run()
