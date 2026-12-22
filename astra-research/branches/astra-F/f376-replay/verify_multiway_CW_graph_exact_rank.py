from itertools import product
from fractions import Fraction as F
from pathlib import Path
import json

def mul(xs,R):
    z=1
    for x in xs:
        z=R(z*x)
        if not z:return z
    return z
def make(Q,V,blocks,p=None):
    R=(lambda x:x%p) if p else (lambda x:F(x))
    inv=(lambda a:pow(a%p,-1,p))if p else (lambda a:F(1,a))
    D=Q+2
    unit=[1]+[0]*(D-1)
    terms=[]
    w=[0]*Q; c=0
    by_leg=[[0]*Q for _ in range(V)]
    const_by_leg=[0]*V
    for B in blocks:
        m=len(B);r=m-2;X=list(range(1,r+1))
        if m==2:
            for i in range(1,Q+1):
                terms.append((1,[[int(j==i)for j in range(D)] if k in B else unit for k in range(V)]))
            continue
        L=[R(inv(R(x*x))*mul([R((-y)*inv(x-y))for y in X if y!=x],R))for x in X]
        M=[R(sum(a*pow(x,k)for a,x in zip(L,X)))for k in range(m+1)]
        assert M[2]==1 and not any(M[k] for k in range(3,m))
        const_by_leg[B[0]]=R(const_by_leg[B[0]]-Q*M[0])
        for i in range(1,Q+1):
            for v in B:by_leg[v][i-1]=R(by_leg[v][i-1]-M[1])
            for a,x in zip(L,X):terms.append((a,[[1]+[x*int(i==j) for j in range(1,Q+1)]+[0] if v in B else unit for v in range(V)]))
            terms.append((R(-M[m]),[[int(j==i)for j in range(D)] if v in B else unit for v in range(V)]))
    for v in range(V):
        terms.append((1,[[const_by_leg[v]]+by_leg[v]+[1] if u==v else unit for u in range(V)]))
    return terms

spec=[(1,1,()),(2,4,((0,1),(1,2),(0,3))),(1,6,((0,1,2),(2,3),(3,4,5))),
      (2,5,((0,1,2),(3,4))),(3,4,((0,1,2,3),)),(1,7,(tuple(range(7)),)),
      (2,5,(tuple(range(5)),)),(1,6,((0,1,2),(3,4))), (1,9,(tuple(range(9)),))]
checks=0;fixtures=0
for q,n,bs in spec:
    E=[(i,j)for B in bs for i in B for j in B if i<j]
    assert len(set(E))==len(E)
    for p in (None,2,3,5,7,11):
        b=max([1]+[len(B)-1 for B in bs])
        if p and p<b:continue
        R=(lambda x:x%p) if p else (lambda x:F(x))
        T=make(q,n,bs,p)
        assert len(T)==q*sum(len(B)-1 for B in bs)+n
        for I in product(range(q+2),repeat=n):
            inds=[i for i in range(n)if I[i]]
            target=int((len(inds)==1 and I[inds[0]]==q+1)or
                       (len(inds)==2 and tuple(inds) in E and I[inds[0]]==I[inds[1]]<=q))
            assert R(sum(a*mul([row[j]for row,j in zip(L,I)],R)for a,L in T))==target
            checks+=1
        fixtures+=1

# Symmetric W term: coefficient-X functional on Lagrange hyperplane for
# nonzero nodes with zero reciprocal sum.
syms=0
for m in range(2,41):
    xs=[F(1,i)for i in range(1,m)]+[F(-2,m*(m-1))]
    assert len(set(xs))==m and sum(1/x for x in xs)==0
    def coeff1(x):
        a,b=F(1),F(0)
        for y in xs:
            if x!=y:a,b=-a*y/(x-y),(a-y*b)/(x-y)
        return b
    L=[coeff1(x)for x in xs]
    assert [sum(a*x**i for a,x in zip(L,xs))for i in range(m+1)]==[int(i==1)for i in range(m+1)]
    syms+=m+1
r=dict(status='PASS',ordinary_graph_fixtures=fixtures,ordered_tensor_coefficients=checks,symmetric_W_moments=syms)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
