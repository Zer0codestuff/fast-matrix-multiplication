from itertools import combinations, product
from fractions import Fraction
from collections import Counter
import json

def rk(A):
    A=[[Fraction(x) for x in row] for row in A]
    if not A: return 0
    p=0
    for j in range(len(A[0])):
        i=next((i for i in range(p,len(A)) if A[i][j]),None)
        if i is None: continue
        A[i],A[p]=A[p],A[i]
        A[p]=[x/A[p][j] for x in A[p]]
        for k in range(p+1,len(A)):
            if A[k][j]:
                q=A[k][j]
                A[k]=[x-q*y for x,y in zip(A[k],A[p])]
        p+=1
        if p==len(A): break
    return p

def det(M):
    M=[list(r) for r in M]; s=1; last=1
    for j in range(len(M)-1):
        p=next((i for i in range(j,len(M)) if M[i][j]),None)
        if p is None: return 0
        if p!=j:
            M[p],M[j]=M[j],M[p]; s=-s
        a=M[j][j]
        for i,k in product(range(j+1,len(M)),repeat=2):
            z=M[i][k]*a-M[i][j]*M[j][k]
            assert z%last==0
            M[i][k]=z//last
        for i in range(j+1,len(M)): M[i][j]=0
        last=a
    return s*M[-1][-1]

def constraint(eqs):
    piv=[row[0][0] for row in eqs]
    out=[]
    for j in range(6):
        if j in piv: continue
        v=[int(i==j) for i in range(6)]
        for row in eqs:
            k,c=row[0]
            assert c==1 and not (set(i for i,_ in row[1:])&set(piv))
            v[k]=-sum(v[i]*x for i,x in row[1:])
        out.append(v)
    return out

cases={
    "L2t": ([[(0,1),(3,1)],[(2,1),(5,1)]],12),
    "L1t_plus_scalar": ([[(0,1),(5,1)],[(2,1)]],11),
    "diagonal": ([[(0,1)],[(3,1)]],10),
    "Jordan": ([[(0,1),(3,1)],[(1,1)]],10),
}
def wedges():
    report={}
    for name,(eqs,k) in cases.items():
        A=constraint(eqs)
        rows=list(product(range(3),combinations(range(4),3)))
        cols=list(product(range(2),combinations(range(4),2)))
        W=[]
        for i,J in rows:
            row=[]
            for j,I in cols:
                row.append(sum((-1)**sum(h<a for h in I)*A[a][2*i+j]
                    for a in range(4) if a not in I and tuple(sorted(I+(a,)))==J))
            W.append(row)
        assert len(rows)==len(cols)==12 and rk(W)==k
        for (I,J) in product(combinations(range(12),k),repeat=2):
            d=det([[W[i][j] for j in J] for i in I])
            if abs(d)==1:
                report[name]=dict(rows=I,cols=J,det=d)
                break
        assert name in report
    return report

def arithmetic():
    count=0
    for n in (120,121,300,10001):
        for m in (2*n-1,2*n,3*n,n*n,10**20):
            for d0,d in product(range(2,20),range(1,8)):
                if d>=2: assert d*(m+3)+d0*(n-12-3*d)>=m+3*n
                elif d0>=4: assert m+3+d0*(n-3)>=m+3*n
                else: assert 3*(m-6)+10*n>3*(m+3*n)
                count+=1
    return count

def fixtures():
    # Rectangular coordinate optimizer, plus exact shared-bank cycle.
    counts=[]
    for m,n,K,b in [(11,5,4,3),(120,60,8,7),(240,120,5,3),
                  (239,120,10,8),(1009,121,5,3),(7000,120,4,3)]:
        k=K-b
        A=[{i for i in range(m)} if l<k else {0} if l<k+3 else set() for l in range(K)]
        B=[{n-1} if l==0 else set() if l<k else set(range(n)) for l in range(K)]
        assert sum(map(len,A))==m*k+3 and sum(map(len,B))==n*b+1
        target={(i,l,j) for l in range(K) for i in A[l] for j in B[l]}
        assert len(target)==m+3*n
        out=Counter()
        z0=(0,0,n-1)
        def x(i,j): return (i*(n-1)+j+1,0)
        def y(i,j): return (i*(n-1)+j+1,n-1)
        def add(L,R,C):
            for (a,e,p),(b,f,q),(c,g,r) in product(L,R,C):
                out[e+f+g,a,b,c]+=p*q*r
        for i,j in product(range(3),range(n)):
            L=[((0,k+i),0,1)];R=[((0,j),0,1)]
            if i<2 and j<n-1:
                L.append((x(i,j),1,1));R.append((y(i,j),1,1))
            elif i==2 and j<n-1:
                L.extend((x(h,j),1,-1) for h in range(2))
            elif i<2 and j==n-1:
                R.extend((y(i,h),1,-1) for h in range(n-1))
            else: L.append(((0,0),2,1))
            add(L,R,[((k+i,j),0,1),((0,n-1),-2,1)])
        add([((0,k+i),0,1) for i in range(3)],[((0,j),0,1) for j in range(n)],[((0,n-1),-2,-1)])
        for i in range(2*n-1,m):
            add([((i,0),0,1)],[((i,n-1),0,1)],[((0,n-1),0,1)])
        expected={(0,(i,l),(i,j),(l,j)) for i,l,j in target}
        assert {k:v for k,v in out.items() if k[0]<=0 and v}!={}
        assert {k:v for k,v in out.items() if k[0]<=0 and v}=={k:1 for k in expected}
        counts.append([m,n,K,b,len(expected),m+n+2])
    return counts

print(json.dumps(dict(koszul_unit_minors=wedges(),integer_ledger=arithmetic(),
                      laurent_coefficients=fixtures()),sort_keys=True,separators=(',',':')))
