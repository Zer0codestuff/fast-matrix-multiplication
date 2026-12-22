from collections import Counter,defaultdict
from itertools import product
import json


def add(out,A,B,C):
    for (x,e,a),(y,f,b),(z,g,c) in product(A,B,C):
        out[e+f+g,x,y,z]+=a*b*c


def replay(n,K,b):
    q=K-b;m=2*n; t=3
    ac=[m if k<q else int(k in range(q,q+t)) for k in range(K)]
    bc=[n if k>=q else int(k==0) for k in range(K)]
    assert sum(ac)==m*(K-b)+3 and sum(bc)==n*b+1
    assert sum(a*d for a,d in zip(ac,bc))==5*n
    out=Counter();count=0
    W=(0,n-1)
    u=lambda i,j: (1+i*(n-1)+j,0)
    d=lambda i,j: (1+i*(n-1)+j,n-1)
    for j in range(n):
        for i in range(t):
            X=[((0,q+i),0,1)];Y=[((0,j),0,1)]
            if j<n-1:
                if i<t-1:
                    X.append((u(i,j),1,1));Y.append((d(i,j),1,1))
                else:X.extend((u(k,j),1,-1) for k in range(t-1))
            elif i<t-1:Y.extend((d(i,l),1,-1) for l in range(n-1))
            else:X.append(((0,0),2,1))
            add(out,X,Y,[((q+i,j),0,1),(W,-2,1)]);count+=1
    add(out,[((0,q+i),0,1) for i in range(t)],
            [((0,j),0,1) for j in range(n)],[(W,-2,-1)]);count+=1
    for i in range((t-1)*(n-1)+1,m):
        add(out,[((i,0),0,1)],[((i,n-1),0,1)],[(W,0,1)]);count+=1
    expected=set((0,(0,q+i),(0,j),(q+i,j)) for i,j in product(range(t),range(n)))
    expected.update((0,(i,0),(i,n-1),W) for i in range(m))
    assert len(expected)==5*n
    assert {k:v for k,v in out.items() if k[0]<=0 and v}=={k:1 for k in expected}
    assert count==3*n+2
    return n,K,b,len(expected),count


def ledger():
    tests=0
    for n in range(120,400):
        for c in (2,3):
            for d in range(1,8):
                nn=n-(c-1)*(d-1)
                for d0 in range(1,6):
                    if d0*nn>=5*n:continue
                    e=2*n+3-(c-1)*d0
                    q=(e-d0)*d
                    lower=q+max(d0,3)*nn
                    if d>=2 or (d==1 and d0>=4): assert lower>=5*n
                    else: assert lower>=5*n-6
                    tests+=1
        for qplus in range(1,7):
            for r in range(1,4):
                for q in range(1,5):
                    if qplus>1 or q>1:
                        assert 2*n*qplus+q*(n-5-qplus*(1+r))+3*qplus>3*n+1
    return tests

res=[replay(n,K,b) for n,K in [(3,4),(12,7),(119,19),(120,5),(121,39),(2000,76)] for b in sorted({3,max(3,K//2),K-1})]
print(json.dumps(dict(rectangular=res,integer_ledger=ledger()),separators=(',',':'),sort_keys=True))
