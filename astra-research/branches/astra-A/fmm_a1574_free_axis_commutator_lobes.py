"""Use cofactor-factor test via cross product for rank-one update to C rank-seven commutators."""
from pathlib import Path
import itertools as it,json,random,collections as co
import sympy as sp
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1573_free_boundary_dyad_adjugate_pilot import piv,P,DIM

def coords(H,h):
 a,b=(h+1)%3,(h+2)%3;n=DIM
 order=lambda j,i,k:tuple((j if s==h else i if s==a else k)for s in range(3))
 return [[[int(H.get(order(j,i,k),0))for k in range(n)]for i in range(n)]for j in range(n)]
def ops(H,f,u,v,mod=None):
 n=DIM
 def mat(x):
    A=[[sum(v*s[i][j]for v,s in zip(x,H))for j in range(n)]for i in range(n)]
    return sp.Matrix(A) if mod is None else nmod_mat([[x%mod for x in r]for r in A],mod)
 N=mat(f)
 if not N.det():return None
 G=N.inv();X=mat(u);Y=mat(v);GX=G*X;GY=G*Y
 K=X*GY-Y*GX
 col=lambda M: M[:,8] if mod is None else nmod_mat([[int(M[i,8])]for i in range(n)],mod)
 row=lambda M: M[8,:] if mod is None else nmod_mat([[int(M[8,i])for i in range(n)]],mod)
 a0=col(sp.eye(9) if mod is None else nmod_mat([[int(i==j)for j in range(n)]for i in range(n)],mod));a1=col(X*G);a2=col(Y*G)
 b0=a0.T if mod is None else a0.transpose();b1=row(GX);b2=row(GY)
 tp=sp.Matrix if mod is None else lambda V:nmod_mat(V,mod)
 U=tp([[a[i,0] if mod is None else int(a[i,0])for a in (a0,a1,a2)]for i in range(n)])
 V=tp([[b[0,j] if mod is None else int(b[0,j])for j in range(n)]for b in (b0,b1,b2)])
 if mod is None:
    c=list(K.rref()[1]);r=list(K[:,c].T.rref()[1])
 else:
    c=piv(K);r=piv(nmod_mat([[int(K[i,j])for i in range(n)]for j in c],mod))
 if len(r)!=7:return len(r),None,None
 r0=[i for i in range(n)if i not in r];c0=[j for j in range(n)if j not in c]
 def ext(M,R,C):return M.extract(R,C) if mod is None else tp([[int(M[i,j])for j in C]for i in R])
 Ki=ext(K,r,c).inv()
 J=ext(U,r0,[0,1,2])-ext(K,r0,c)*Ki*ext(U,r,[0,1,2])
 Q=ext(V,[0,1,2],c0)-ext(V,[0,1,2],c)*Ki*ext(K,r,c0)
 def cross(a,b):return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
 rows=[[J[i,j]if mod is None else int(J[i,j])for j in range(3)]for i in range(2)]
 cols=[[Q[i,j]if mod is None else int(Q[i,j])for i in range(3)]for j in range(2)]
 def conv(w):return [sum(a*b for a,b in zip(w,L)) for L in zip(f,u,v)]
 C1=conv(cross(*rows));C2=conv(cross(*cols))
 return len(r),C1,C2
def main():
 H={t:int(v)for t,v in exact().items()if 9 not in t};rr=random.Random(741928);out=[]
 for axis in range(3):
    K=coords(H,axis);hist=co.Counter();tests=[];span=[]
    for j in range(750):
        f,u,v=[[rr.randint(-2,2)for _ in range(DIM)]for _ in range(3)]
        data=ops(K,f,u,v,P)
        if data is None:continue
        r,L,R=data
        hist[(r,bool(L and any(x%P for x in L)),bool(R and any(x%P for x in R)))]+=1
        if not L or not any(x%P for x in L)or not any(x%P for x in R):continue
        M=[(L[i]*R[j]+(0 if i==j else L[j]*R[i]))%P for i in range(DIM)for j in range(i,DIM)]
        if nmod_mat(span+[M],P).rank()<=len(span):continue
        span.append(M)
        r,L,R=ops(K,f,u,v)
        assert r==7
        def prim(V):
           V=sp.Matrix(V)*sp.ilcm(*(a.q for a in V))
           return [int(a/sp.igcd(*list(V))) for a in V]
        tests.append(dict(f=f,u=u,v=v,factor_L=prim(L),factor_R=prim(R)))
    print(axis,dict(hist),'span',len(span),flush=True)
    out.append(dict(axis=axis,hist=[[list(k),v]for k,v in hist.items()],tests=tests))
 with Path('FMM-A1574-free-axis-commutator-lobes-result.json').open('x')as file:json.dump(out,file,indent=2)
if __name__=='__main__':main()
