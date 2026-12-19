"""Finite exact Q certificate excluding rank≤10 for the E36 7³ residual."""
from pathlib import Path
from random import Random
from itertools import product,combinations
from fractions import Fraction as F
import json,time,sys
from flint import fmpq,fmpq_mat,nmod_mat
from E55_shared_commutator_images import core,P
p=Path(__file__).resolve().parent
def shape(M):return M.nrows(),M.ncols()
def rows(M):return [[M[i,j]for j in range(M.ncols())]for i in range(M.nrows())]
def mat(L):return fmpq_mat(L)
def mr(*A):
    return mat([u for X in A for u in rows(X)])
def exact_null(A):
    B,r=A.rref();m,n=shape(B);C=[]
    K=[next(j for j in range(n)if B[i,j])for i in range(r)]
    for j in range(n):
        if j in K:continue
        X=[fmpq(0)]*n;X[j]=1
        for i,k in enumerate(K):X[k]=-B[i,j]
        C.append(X)
    return mat(C).transpose() if C else mat(n,0)
def mod(A):
    q=lambda x:int(x.numerator)*pow(int(x.denominator),-1,P)%P
    return nmod_mat([[q(t)for t in z]for z in rows(A)],P)
def intersect_normals(L,n,Q):
    # L lists solution columns for the linear image maps.
    E=[mat([[L[h*n+i,k]for k in range(L.ncols())]for i in range(n)])for h in Q]
    F0=mr(*(exact_null(A.transpose()).transpose()for A in E))
    Y,r=F0.rref();Y=mat(rows(Y)[:r])
    Zd=[Y*A for A in E]
    Z=mr(*Zd);assert Z.rank()==1,('quotient map not rank1',shape(Z),Z.rank())
    i=next(i for i in range(Z.ncols())if any(Z[j,i]for j in range(Z.nrows())))
    out=[mat([[q[j,i]]for j in range(r)])for q in Zd]
    return Y,out
def first_nonzero(A):
    return next((i,j)for i,j in product(range(A.nrows()),range(A.ncols()))if A[i,j])
def factor_recover(k,G,blk):
    """From D_ij=X_j G_i−X_i G_j recover all X_i."""
    m0=len(G);q0=G[0].ncols()
    i,j,l,r=next((i,j,l,r)for i,j in combinations(range(m0),2)for l,r in combinations(range(q0),2)if G[i][0,l]*G[j][0,r]-G[j][0,l]*G[i][0,r])
    M=mat([[-G[j][0,l],-G[j][0,r]],[G[i][0,l],G[i][0,r]]]);D=blk[i,j]
    A=mat([[D[x,l],D[x,r]]for x in range(D.nrows())])*M.inv()
    X=[None]*m0;X[i]=mat([[A[x,0]]for x in range(D.nrows())]);X[j]=mat([[A[x,1]]for x in range(D.nrows())])
    l=next(z for z in range(q0)if G[i][0,z])
    for h in range(m0):
        if X[h] is not None:continue
        if h>i:
            J=blk[i,h]+X[i]*G[h]
        else:
            J=-blk[h,i]+X[i]*G[h]
        X[h]=mat([[J[x,l]/G[i][0,l]]for x in range(J.nrows())])
    assert all(blk[i,j]==X[j]*G[i]-X[i]*G[j]for i,j in combinations(range(m0),2))
    return X
def attempt(T,I,ri,tries=128):
    n=len(T);rg=Random(139871+ri)
    rand=lambda:[rg.randrange(-7,8)for _ in range(n)]
    def M(u):return mat([[sum(u[k]*T[k][i][j]for k in range(n))for j in range(n)]for i in range(n)])
    A=M(I);Ia=A.det()
    if not Ia:return None
    V=A.inv();Lm=[M([int(i==j)for i in range(n)])*V for j in range(n)]
    try:L0=[mod(U)for U in Lm]
    except ValueError:return None
    d=lambda z,Q:sum((x*U for x,U in zip(z,Q,strict=True)),Q[0]*0)
    def mnormal(R):
        Z,r=R.nullspace();assert r==1
        return [int(Z[i,0])for i in range(n)]
    Ym=[];Zm=[];choices=[]
    P0=[[I[h]if k==i else 0 for h in range(n)for i in range(n)]for k in range(n)]
    Y0=[[x%P for x in t]for t in P0];Z0=Y0[:]
    for v in range(tries):
       a,b=rand(),rand();A,B=d(a,L0),d(b,L0);D=A*B-B*A;rk=D.rank()
       if rk==7:return dict(kind='rank7-commutator',I=I,test=[a,b])
       if rk<6:continue
       H=mnormal(D.transpose());J=mnormal(D)
       Ya=[[(x*y)%P for x in u for y in H]for u in (a,b)];Za=[[(x*y)%P for x in u for y in J]for u in (a,b)]
       old=(len(Y0),len(Z0))
       TH=[]
       for R,S in [(Y0,Ya),(Z0,Za)]:
           bb=[]
           for S0 in S:
              ap=nmod_mat(R+[S0],P).rank()>len(R)
              if ap:R.append(S0)
              bb.append(ap)
           TH.append(bb)
       if (len(Y0),len(Z0))!=old:choices.append((a,b,TH))
       if min(len(Y0),len(Z0))>=24:break
    else:return None
    for a,b,(S0,S1) in choices:
        A,B=d(a,Lm),d(b,Lm);D=A*B-B*A
        YY=exact_null(D.transpose());ZZ=exact_null(D)
        if shape(YY)[1]==0:return dict(kind='rank7-commutator',I=I,test=[a,b])
        assert shape(YY)[1]==shape(ZZ)[1]==1
        for flag,u in zip(S0,(a,b)):
            if flag:Ym.append([fmpq(x)*YY[i,0]for x in u for i in range(n)])
        for flag,u in zip(S1,(a,b)):
            if flag:Zm.append([fmpq(x)*ZZ[i,0]for x in u for i in range(n)])
    U=exact_null(mat(P0+Ym));W=exact_null(mat(P0+Zm))
    gens=[i for i in range(n)if i!=next(j for j,x in enumerate(I)if x)]
    L,F0=intersect_normals(U,n,gens);R,G0=intersect_normals(W,n,gens);G=[q.transpose()for q in G0]
    B0={};P1={};Q1={};rho=None
    for i,j in combinations(range(len(gens)),2):
        X,Y=Lm[gens[i]],Lm[gens[j]];D=X*Y-Y*X;B0[i,j]=D;P1[i,j]=D*R.transpose();Q1[i,j]=-(L*D).transpose()
        K=F0[j]*G[i]-F0[i]*G[j]
        if rho is None and any(t for q in rows(K)for t in q):
            l,k=first_nonzero(K);rho=(L*D*R.transpose())[l,k]/K[l,k]
    if not rho:return None
    assert all(L*D*R.transpose()==rho*(F0[j]*G[i]-F0[i]*G[j])for(i,j),D in B0.items())
    X=factor_recover(0,G,P1);Z=[u.transpose()for u in factor_recover(0,[u.transpose()for u in F0],Q1)]
    E={ (i,j):D-(X[j]*Z[i]-X[i]*Z[j])/rho for(i,j),D in B0.items()}
    for zz in range(20):
        u=rand();v=rand();U=mat([u]);V=mat([[k]for k in v]);K=[[0]*len(gens)for _ in gens]
        for(i,j),D in E.items():K[i][j]=(U*D*V)[0,0];K[j][i]=-K[i][j]
        delta=mat(K).det()
        if delta:
           return dict(kind='schur-skew-rank6',I=I,tests=choices,quotient_ranks=list(map(int,(L.nrows(),R.nrows()))),identity_slice_det=str(Ia),rho=str(rho),u=u,v=v,det=str(delta))
    return None

def run(goal):
 T=core();t0=time.perf_counter();W=[];I0=[-1,2,-3,1,1,-1,2]
 for z in range(300):
    x=0 if z==0 else (z+1)//2*(1 if z%2 else -1)
    I=[a+(x**i if i else 0)for i,a in enumerate(I0)]
    R=attempt(T,I,z)
    if R:
        W.append(dict(node=x,**R))
        (p/'E59-E36-rank35-exact-finite-slice-certificate.json').write_text(json.dumps(dict(R0=I0,count=len(W),failures=z+1-len(W),witnesses=W),indent=2)+'\n')
        print(z,x,len(W),R['kind'],round(time.perf_counter()-t0,2),flush=True)
        if len(W)>=goal:return
    else:print(z,x,'skipped',flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
