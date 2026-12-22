from itertools import product,combinations
from random import Random
from collections import Counter
import json
from pathlib import Path
rng=Random(411);out=Counter();p=2
def mm(A,B):
    return [[sum(a*b for a,b in zip(r,c))%p for c in zip(*B)]for r in A]
def tr(A):return list(map(list,zip(*A)))
def eye(n):return [[int(i==j) for j in range(n)]for i in range(n)]
def sub(A,B):return [[(x-y)%p for x,y in zip(a,b)]for a,b in zip(A,B)]
def add(A,B):return [[(x+y)%p for x,y in zip(a,b)]for a,b in zip(A,B)]
def neg(A):return [[(-x)%p for x in a]for a in A]
def inv(A):
    n=len(A);B=[r.copy()+s for r,s in zip(A,eye(n))]
    for j in range(n):
        i=next((i for i in range(j,n)if B[i][j]),None)
        if i is None:return
        B[j],B[i]=B[i],B[j];z=pow(B[j][j],-1,p);B[j]=[(z*x)%p for x in B[j]]
        for i in range(n):
            if i==j:continue
            u=B[i][j]
            if u:B[i]=[(a-u*b)%p for a,b in zip(B[i],B[j])]
    return [r[n:] for r in B]
class Basis:
    def __init__(self):self.R={}
    def add(self,r):
        a=list(r)
        for i,b in sorted(self.R.items()):
            v=a[i]
            if v:a=[(x-v*y)%p for x,y in zip(a,b)]
        for i,x in enumerate(a):
            if x:
                z=pow(x,-1,p);self.R[i]=[(z*y)%p for y in a];return True
        return False
    def rows(self):return list(self.R.values())
def rank(A):
    B=Basis()
    for r in A:B.add(r)
    return len(B.R)
def pairing(A,x,y):return sum(a*b for a,b in zip(mm([x],A)[0],y))%p
def compatible(G,S,x):return all(not pairing(A,x,y) for A in G for y in S)
def stable_iso(J,P,Q):
    n=len(J);L=Basis()
    while len(L.R)<n//2:
        for v in product(range(p),repeat=n):
            S=Basis()
            for a in L.rows():S.add(a)
            if not S.add(v):continue
            T=[v];good=compatible([J],L.rows(),v)
            while T and good:
                x=T.pop()
                for A in (P,Q):
                    y=mm([x],tr(A))[0]
                    if not compatible([J],S.rows(),y):
                        good=False;break
                    if S.add(y):T.append(y)
            if good:
                L=S;break
        else:raise AssertionError('no stable isotropic extension')
        out['invariant_lagrangian_extension_steps']+=1
    return L.rows()
def graph(W,make_singular):
    G=sum(([i]*w for i,w in enumerate(W)),[]);N=len(G);A=[[0]*N for _ in range(N)]
    for i,j in combinations(range(N),2):
        if G[i]==G[j]:continue
        if make_singular and i<W[0]+W[1]<=j and i==0:continue
        A[i][j]=A[j][i]=rng.randrange(p)
    O=[[[A[i][j]*(int(G[j]==k)-int(G[i]==k))%p for j in range(N)]for i in range(N)]for k in range(4)]
    return G,A,O,add(O[2],O[3])
def brute_iso(O,d,prefix=()):
    if len(prefix)==d:return list(prefix)
    n=len(O[0])
    # RREF row generation: choose next pivot after the last pivot.
    start=1+next(i for i,x in enumerate(prefix[-1])if x) if prefix else 0
    for j in range(start,n-(d-len(prefix))+1):
        for R in product(range(p),repeat=n-j-1):
            v=(0,)*j+(1,)+R
            if compatible(O,prefix,v):
                S=brute_iso(O,d,(*prefix,v))
                if S:return S

def verify_kernel(W,G,A,O,L,d):
    assert rank(L)==d
    assert all(compatible(O,L,v)for v in L)
    X=[];levels=[];D=[]
    for h in range(4):
        choices=[j for j,k in enumerate(G) if k==h];S=Basis()
        base=[]
        for x in L:
            b=[x[j] for j in choices]
            if S.add(b):base.append(x)
        Y=[]
        for x in base:
            y=[x[i] if k==h else 0 for i,k in enumerate(G)]
            Y.append(y)
        X.extend(Y);levels.extend([h]*len(Y));D.append([[-pairing(A,x,y)%p for y in Y]for x in base])
    T=mm(mm(X,A),tr(X))
    o=0
    for D0 in D:
        assert tr(D0)==D0
        for i,r in enumerate(D0):
            for j,a in enumerate(r):T[o+i][o+j]=a
        o+=len(D0)
    assert rank(T)+d<=o
    assert sum(W)-o+rank(T)<=sum(W)-d
    out['completion_and_kernel_crosschecks']+=1

for p in (2,3,5,7,11):
    for W in ((1,1,1,1),(2,1,1,2),(2,2,2,2)):
        for t in range(20):
            while True:
                G,A,O,J=graph(W,False);K=inv(J)
                if K is not None:break
            P=neg(mm(K,O[0]));Q=mm(K,O[2]);d=sum(W)//2
            assert mm(P,P)==P and mm(Q,Q)==Q
            assert mm(tr(P),J)==mm(J,P) and mm(tr(Q),J)==mm(J,Q)
            S=stable_iso(J,P,Q)
            assert all(rank(S+[y])==d for y in mm(S,tr(P))+mm(S,tr(Q)))
            verify_kernel(W,G,A,O,S,d)
            out['invertible_native_cross_fixtures']+=1
    for t in range(10):
        W=(1,1,1,1) if p!=2 or t<5 else (2,2,2,2)
        G,A,O,J=graph(W,True);assert inv(J) is None
        S=brute_iso(O,sum(W)//2);assert S
        verify_kernel(W,G,A,O,S,sum(W)//2)
        out['singular_cross_existence_fixtures']+=1
res={'status':'PASS',**out}
print(json.dumps(res,indent=2))
Path(__file__).with_name('result.json').write_text(json.dumps(res,indent=2)+'\n')

