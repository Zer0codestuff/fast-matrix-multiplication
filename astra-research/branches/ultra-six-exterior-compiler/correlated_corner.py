#!/usr/bin/env python3
"""Exact inverse-pair correlated corner lifts, with a pinned rectangular example."""
from exterior_compile import *

def conj(d,T,p,q,i,j,t,beta):
    n=d[0];assert d==(n,n+1,n+1)
    U=[]
    for w,A,B0,C in T:
        X={a*n+b:v for k,v in A.items()for a,b in [divmod(k,n+1)]if b<n}
        for a in range(n):
            x=A.get(a*(n+1)+n,Q(0))+((t*A.get(i*(n+1)+n,Q(0)))if a==j else 0)
            k=a*n+p;X[k]=X.get(k,Q(0))+x
        Y={a*n+b:v for k,v in B0.items()for a,b in [divmod(k,n+1)]if a<n and b<n}
        z=B0.get((n+1)**2-1,Q(0))-B0.get(p*(n+1)+q,Q(0))
        for k,b in beta.items():Y[k]=Y.get(k,Q(0))+z*b
        Z={a*n+b:v for k,v in C.items()for a,b in [divmod(k,n)]if a<n}
        for b in range(n):
            x=C.get(n*n+b,Q(0))-((t*C.get(n*n+j,Q(0)))if b==i else 0)
            k=q*n+b;Z[k]=Z.get(k,Q(0))+x
        U.append((w,*[F1 for F in (X,Y,Z)for F1 in [{k:x for k,x in F.items()if x}]]))
    return [(w,*V)for w,*V in U if all(V)]

def classic(n):
    return [(Q(1),{(n+1)*i+j:Q(1)},{(n+1)*j+k:Q(1)},{n*k+i:Q(1)})
       for i,j,k in product(range(n),range(n+1),range(n+1))]
if __name__=='__main__':
    for n in (2,3,4):
        T=classic(n);U=conj((n,n+1,n+1),T,0,n-1,0,1,Q(2),{0:Q(1),n*n-1:Q(-1)})
        e.verify((n,)*3,U)
        print(json.dumps(dict(parent='classical',target=n,exact=True,counts=len(U),equations=n**6)),flush=True)
    for f in map(Path,sys.argv[1:]):
        d,T=import_seed(f);e.verify(d,T);n=d[0];best=len(T);rec=None
        for p,q in product(range(n),repeat=2):
            for i,j in combinations(range(n),2):
                U=conj(d,T,p,q,i,j,Q(1),{p*n+q:Q(1)})
                if len(U)<best:
                    best=len(U);rec=(p,q,i,j);e.verify((n,)*3,U)
        print(json.dumps(dict(parent=f.name,target=n,exact=True,counts=best,equations=n**6,chart=rec)),flush=True)
