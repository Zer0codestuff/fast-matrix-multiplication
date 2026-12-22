"""Finite exact normal-form probes, plus independent signed shared-sum replay."""
from itertools import product
from random import Random
from collections import Counter

def invert(M,p):
    n=len(M)
    X=[[int(y)%p for y in row]+[int(i==j) for j in range(n)]
       for i,row in enumerate(M)]
    for j in range(n):
        q=next((i for i in range(j,n) if X[i][j]),None)
        if q is None: return
        X[j],X[q]=X[q],X[j]
        pj=pow(X[j][j],-1,p)
        X[j]=[x*pj%p for x in X[j]]
        for i in range(n):
            if i==j: continue
            b=X[i][j]
            X[i]=[(x-b*y)%p for x,y in zip(X[i],X[j])]
    return [row[n:] for row in X]

def rank(M,p):
    M=[[x%p for x in r] for r in M if any(x%p for x in r)]
    i=0
    for j in range(len(M[0]) if M else 0):
        q=next((u for u in range(i,len(M)) if M[u][j]),None)
        if q is None: continue
        M[i],M[q]=M[q],M[i]
        for u in range(i+1,len(M)):
            bi,bq=M[u][j],M[i][j]
            M[u]=[(x*bq-y*bi)%p for x,y in zip(M[u],M[i])]
        i+=1
    return i

def sample(p,k,rng):
    while True:
        b=[ [rng.randrange(2) for j in range(k)]+[0] for i in range(k)]
        # Columns are chosen pivot lifts alpha_i=-b_i and kernel x=ones.
        basis=list(map(list,zip(*[[-x for x in row] for row in b]+[[1]*(k+1)])))
        inv=invert(basis,p)
        if inv: break
    W=inv[:k]
    z=[[rng.randrange(1,p) for j in range(k+1)] for i in range(k)]
    t=[rng.randrange(1,p) for i in range(k)]
    W=[[x*pow(t[i],-1,p)%p for x in row] for i,row in enumerate(W)]
    def val(i,h,a,c):
        signed=lambda x,u: u if x==0 else -u
        raw=[z[i][j]*pow(z[h][j],-1,p)*signed(c,t[h])
             if b[i][j]==a and b[h][j]==c else 0 for j in range(k+1)]
        return [sum(x*y for x,y in zip(row,raw))%p for row in W]
    count=Counter()
    for i,h in product(range(k),repeat=2):
        Z=[val(i,h,a,c) for a,c in product(range(2),repeat=2)]
        if i==h:
            assert all(Z[0][j]==Z[3][j]==int(j==i) and Z[1][j]==Z[2][j]==0
                       for j in range(k))
        else:
            assert (r:=rank(Z,p))>=2
            count[r]+=1
    return count

def shared(k):
    def entry(i,x,y,a,b):
        s=int(a==b==0)
        l=int(x==i and a==1)+int(x!=i and a==0)
        r=int(y==i and b==1)-int(y!=i and b==0)
        return s+l*r
    n=0
    for (i,x,y),(a,b) in product(product(range(k),repeat=3), product(range(2),repeat=2)):
        if x==y: want=int(x==i and a==b)
        elif i==x: want=int(b==0)*(1-2*a)
        elif i==y: want=int(a==0)
        else: want=0
        assert entry(i,x,y,a,b)==want,(i,x,y,a,b)
        n+=1
    return n

if __name__=='__main__':
    rng=Random(952)
    for p in (2,3,5,11):
        count=Counter()
        for k in (2,3,4,5,8,10):
            for _ in range(64):
                count.update(sample(p,k,rng))
        print(f'p={p}: exact crossed flattening ranks {dict(sorted(count.items()))}')
    print('signed all-ring shared-sum ordered coefficients:',sum(shared(k) for k in range(2,12)))
