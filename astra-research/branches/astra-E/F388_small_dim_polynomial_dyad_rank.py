"""Small residual rational polynomial rank and membership after constant columns."""
from itertools import product
from flint import fmpq_poly,fmpq_mat
from F353_orly74_nonlinear_arc_all_rational_endpoints import det
from F40_cross_group_rank_substitution import cols,rows,ys
z0=fmpq_poly()
def small(M,T):
    n=len(M[0]);K=[k for k in range(n)if all(U[k].degree()<=0 for U in M)]
    J=[k for k in range(n)if k not in set(K)];R=len(M)
    C=fmpq_mat(R,len(K),[U[k][0]for U in M for k in K]);ic=ys(C);C=cols(C,ic)
    I=ys(C.transpose());I0=sorted(set(range(R))-set(I));P=rows(C,I0)*rows(C,I).inv()
    X=[[M[i][j]-sum((P[h,l]*M[u][j]for l,u in enumerate(I)if P[h,l] and M[u][j]),z0)for j in J]for h,i in enumerate(I0)]
    Y=rows(T,I0)-P*rows(T,I);d=max([0,*[w.degree()for V in X for w in V]]);s=min(len(J),len(I0))
    def ev(z):return fmpq_mat(len(I0),len(J),[w(z)for V in X for w in V])
    r0=-1
    for z in range(s*d+1):
       A=ev(z);r=A.rank()
       if r>r0:r0=r;G=A;sample=z
       if r0==s:break
    j=ys(G);i=ys(cols(G,j).transpose());r=len(j);assert r==r0
    if not r:
       assert not any(w for V in X for w in V)
       f=next((v for v in Y.entries()if v),None)
       return len(ic),r,fmpq_poly([1]),fmpq_poly([f])if f is not None else None,sample,len(J)
    N=[[X[u][v]for v in j]for u in i];D=det(N);assert D and D(sample)
    count=0;P0=None
    for z in [sample,*range((r+1)*d+D.degree()+3)]:
       if not D(z):continue
       B=cols(ev(z),j);Y0=B*rows(B,i).inv()*rows(Y,i)
       if Y0!=Y:
          u,v=next((u,v)for u,v in product(range(Y.nrows()),range(Y.ncols()))if Y0[u,v]!=Y[u,v])
          P0=det([[X[k][l]for l in j]+[fmpq_poly([Y[k,v]])]for k in [*i,u]])
          assert P0 and P0(z);break
       count+=1
    if P0 is None:
       # Only distinct evaluation points count; the sample can be repeated.
       assert count-1>=(r+1)*d+1
    return len(ic),r,D,P0,sample,len(J)
