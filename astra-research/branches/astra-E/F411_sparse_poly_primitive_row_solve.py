"""Sparse rational polynomial elimination removing common row factors at each pivot."""
from itertools import product
import time
def bareiss(M,R,ctx,ttl=None):
    n=len(M);m=len(R[0]);A=[u[:]+v[:]for u,v in zip(M,R,strict=True)]
    Z=ctx.constant(0);one=ctx.constant(1);order=list(range(n));t0=time.perf_counter()
    for k in range(n-1):
       Rn=[sum(bool(A[i][j])for j in range(k,n))for i in range(k,n)]
       Cn=[sum(bool(A[i][j])for i in range(k,n))for j in range(k,n)]
       _,_,i,j=min((A[i][j].total_degree(),(Rn[i-k]-1)*(Cn[j-k]-1),i,j)for i,j in product(range(k,n),repeat=2)if A[i][j])
       if i!=k:A[i],A[k]=A[k],A[i]
       if j!=k:
          for U in A:U[j],U[k]=U[k],U[j]
          order[j],order[k]=order[k],order[j]
       w=A[k][k];V=A[k]
       for i in range(k+1,n):
           X=A[i];c=X[k]
           if not c:continue
           g=w.gcd(c);a=w//g;b=c//g
           for j in range(k+1,n+m):
               if X[j] or V[j]:X[j]=a*X[j]-b*V[j]
           X[k]=Z
           R0=[i for i in range(k+1,n+m)if X[i]]
           if not R0:continue
           g=min((X[i]for i in R0),key=lambda q:q.total_degree())
           if g.total_degree()==0:continue
           for u in R0:
              g=g.gcd(X[u])
              if g.total_degree()==0:break
           if g.total_degree()>0:
              for u in R0:X[u]=X[u]//g
       if ttl and k%3==0:print(ttl,'pivot primitive',k,'degree',w.total_degree(),'terms',len(w.to_dict()),time.perf_counter()-t0,flush=True)
    X=[[Z for j in range(m)]for i in range(n)];Delta=one
    for i in range(n-1,-1,-1):
        N=[Delta*A[i][n+j]-sum((A[i][k]*X[k][j]for k in range(i+1,n)if A[i][k] and X[k][j]),Z)for j in range(m)]
        v=A[i][i];assert v;G=v
        for w in N:
            if w:G=G.gcd(w)
            if G.total_degree()==0:break
        q=v//G
        if q!=one:
           for k in range(i+1,n):
              X[k]=[w*q for w in X[k]]
           Delta*=q
        X[i]=[w//G for w in N]
    N=[None]*n
    for i,j in enumerate(order):N[j]=X[i]
    return N,Delta
