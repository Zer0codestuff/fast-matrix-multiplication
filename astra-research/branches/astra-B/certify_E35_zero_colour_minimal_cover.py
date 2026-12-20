"""Finite discrete cross-check of the minimum and +1 zero-core theorem."""
from itertools import product,permutations
from pathlib import Path
import json

def covers(n):
    V=tuple(range(n));A=list(permutations(V,2));X=[tuple((a>>j)&1 for j in V)for a in range(1<<n)]
    H={}
    for i,j in product(range(len(X)),repeat=2):
        Q=[X[i][a]-X[j][b] for a,b in A];H[i,j]={c:sum((c+q)<<h for h,q in enumerate(Q))for c in range(-1,3)if all(0<=c+q<=1 for q in Q)}
    K=set()
    for i,j,k in product(range(len(X)),repeat=3):
        F,G,H0=H[i,j],H[j,k],H[k,i]
        for x,f in F.items():
            for y,g in G.items():
                z=1-x-y
                if z in H0:K.add((f,g,H0[z]))
    return V,A,sorted(K)

def run(n):
    V,A,U=covers(n);W={a:i for i,a in enumerate(A)};E=[]
    for i,j,k in permutations(V,3):
        E.append((W[i,j],W[j,k],W[k,i]))
    def require(M,exclusion):
        state={}
        for q in E:
            f,=(i for i in range(3)if (M[i]>>q[i])&1)
            if (f,q[f])==exclusion:continue
            for other,g in (((f+1)%3,'kernel'),((f+2)%3,'image')):
                z=(other,q[other]);p=state.setdefault(z,g)
                if p!=g:return False
        return True
    D0=[];D1=[];test0=len(U);test1=0
    for M in U:
        if require(M,None):D0.append(M)
        for k,R in enumerate(M):
            for i in range(len(A)):
                if not R>>i&1:continue
                test1+=1
                if require(M,(k,i)):D1.append((M,k,i))
    assert len(D0)==3 and len(D1)==3*n*(n-1)
    assert all(list(M).count((1<<len(A))-1)==1 for M in D0)
    assert all(M in D0 for M,g,i in D1)
    return dict(n=n,minimum_tested=test0,minimum_survivors=len(D0),one_extra_tested=test1,one_extra_survivors=len(D1))
if __name__=='__main__':
    A=[run(n)for n in (5,6,7)]
    Path('B-E35-ZERO-COLOUR-MINIMAL-COVER-EXACT.json').write_text(json.dumps(A,indent=2)+'\n');print(A,flush=True)
