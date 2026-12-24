#!/usr/bin/env python3
from fractions import Fraction as F
import itertools as I
import json

# Eight coefficients of the x,y,w ring, indexed by subsets.
def mon(mask,value): return [F(value) if i==mask else F(0) for i in range(8)]
def add(a,b): return [x+y for x,y in zip(a,b)]
def sc(a,c): return [x*c for x in a]
def mul(a,b):
    out=mon(0,0)
    for i,j in I.product(range(8),repeat=2):
        if not i&j: out[i|j]+=a[i]*b[j]
    return out
def inv(a):
    assert a[0]
    E=sc(add(a,mon(0,-a[0])),-1/a[0])
    E2=mul(E,E); E3=mul(E2,E)
    return sc(add(add(mon(0,1),E),add(E2,E3)),1/a[0])
def mat(m,n,at): return [[F(at(i,j)) for j in range(n)] for i in range(m)]
def flat(a): return sum(a,[])
def dot(a,b): return sum(x*y for x,y in zip(flat(a),flat(b)))
def mm(a,b): return mat(len(a),len(b[0]),lambda i,j:sum(x*b[z][j] for z,x in enumerate(a[i])))
def rank(A):
    A=[list(map(F,row)) for row in A]; q=0
    for j in range(len(A[0])):
        i=next((i for i in range(q,len(A)) if A[i][j]),None)
        if i is None: continue
        A[i],A[q]=A[q],A[i]
        p=A[q][j]; A[q]=[x/p for x in A[q]]
        for k in range(q+1,len(A)):
            p=A[k][j]; A[k]=[x-p*y for x,y in zip(A[k],A[q])]
        q+=1
        if q==len(A): break
    return q

ledger={'third_jet':0,'reverse':0,'rotated_filters':0}
for m,k,l in ((1,1,1),(2,1,2),(2,3,4),(3,2,2),(4,5,3)):
    Z=mat(m,l,lambda i,j:(i+2)*(j+1)+1)
    U=mat(m,l,lambda i,j:(i+2*j)%5+1)
    V=mat(m,l,lambda i,j:(i+j)%3+1)
    for a,b,c in I.product((-2,1),(1,3),(1,5,11)):
        X=mat(m,k,lambda i,j:(i+1)*a+j)
        Y=mat(k,l,lambda i,j:(j+1)*b-i)
        W=mat(m,l,lambda i,j:(i+1)*c-(j+2))
        T=mm(X,Y)
        u,v=dot(U,Z),dot(V,Z)
        uT,vT=dot(U,T),dot(V,T)
        uW,vW=dot(U,W),dot(V,W)
        for t in (F(1,2),F(1,7),F(1,31)):
            # Normal scalar g(C)=<U,C>²/<V,C>; AB=t²(Z+xy T+w W).
            jac_u=add(add(mon(0,t*t*u),mon(3,t*t*uT)),mon(4,t*t*uW))
            jac_v=add(add(mon(0,t*t*v),mon(3,t*t*vT)),mon(4,t*t*vW))
            iV=inv(jac_v)
            scalar=mul(mul(jac_u,jac_u),iV)
            want=2*uT*uW/v-2*u*(uT*vW+uW*vT)/v**2+2*u*u*vT*vW/v**3
            assert scalar[7]/t**2==want
            # Reverse over ordinary formulas, then specialize w=0 and read xy.
            u0=add(mon(0,t*t*u),mon(3,t*t*uT));v0=add(mon(0,t*t*v),mon(3,t*t*vT))
            iv=inv(v0)
            cot_u=sc(mul(u0,iv),2)
            ratio=mul(u0,iv);cot_v=sc(mul(ratio,ratio),-1)
            assert add(sc(cot_u,uW),sc(cot_v,vW))[3]==want
            ledger['third_jet']+=1
            ledger['reverse']+=1
for m,l in ((2,2),(2,3),(4,3)):
    D=m*l
    L=[[F(i+1) for i in range(D)],[F((i+1)**2) for i in range(D)]]
    rows=list(L)
    for i in range(m):
        for j in range(l):
            rows.extend([[row[k]*(-1 if k//l==i else 1)*(-1 if k%l==j else 1)
                         for k in range(D)] for row in L])
    assert rank(rows)==D
    ledger['rotated_filters']+=1
print(json.dumps(dict(ledger=ledger,total=sum(ledger.values())),sort_keys=True,indent=2))
