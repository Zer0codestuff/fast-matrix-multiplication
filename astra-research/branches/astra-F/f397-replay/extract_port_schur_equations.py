from itertools import product,combinations,permutations
from pathlib import Path
import json

u=(1,1,1,1,0,0)
A=((0,1,0,0,1,1),(1,0,0,1,0,1),(0,0,0,0,1,0),(0,1,0,0,0,0),(1,0,1,0,0,1),(1,1,0,0,1,0))
N=7
one={(0,)*N}
v=[{tuple(int(i==j) for i in range(N))}for j in range(N)]
zero=set()
def prod(A,B):
    C=set()
    for a,b in product(A,B):
        x=tuple(t+u for t,u in zip(a,b))
        C.symmetric_difference_update([x])
    return C
def det(M):
    n=len(M);P=set()
    for pi in permutations(range(n)):
        q=one
        for i,j in enumerate(pi):q=prod(q,M[i][j])
        P^=q
    return P
def fmt(P):
    K=('t','a','b','c','d','e','f')
    return '+'.join(''.join(k+('^'+str(e)if e>1 else '') for e,k in zip(t,K)if e)or'1' for t in sorted(P,reverse=True))or'0'
def tpoly(P):
    z=0
    for a in P:
        assert not any(a[1:])
        z^=1<<a[0]
    return z
def decompose(P,Q,R):
    C=set(P)
    for r in R:
        while C:
            todo=max(C)
            if todo[0]<max(r)[0]:break
            power=todo[0]-max(r)[0]
            Q2=prod({(power,)+(0,)*(N-1)},r)
            if max(Q2)!=todo:break
            C^=Q2
        if not C:return True
    return C==one
def nonzero(P):
    if not P:return False
    r=[set(P)]
    while r[-1] not in( one,zero):
        q=r[-1];tag=(0,)*(N-1)
        if all(v[0]>0 for v in q):r.append({(z[0]-1,)+z[1:]for z in q});continue
        if len(q)%2==0:
            rest=set(q);res=set()
            while rest:
                d=max(rest)[0]-1
                e={(d,)+tag}
                rest^=prod(e,v[0]^one);res^=e
            r.append(res);continue
        return False
    return r[-1]==one
T=[[v[i+1] if i==j else (one if A[i][j] else zero) ^ (v[0] if u[i] and u[j] else zero) for j in range(6)]for i in range(6)]
def Schur(S,r,R=None,C=None):
    if R is None:
        candidates=[]
        for RR in combinations(S,r):
            for CC in combinations(set(S)-set(RR),r):
                D=det([[T[i][j]for j in CC]for i in RR])
                if nonzero(D):candidates.append((max(D)[0],len(D),RR,CC,D))
        if not candidates:return None
        _,_,R,C,D=min(candidates)
    else:D=det([[T[i][j]for j in C]for i in R])
    S1=tuple(x for x in S if x not in R);S2=tuple(x for x in S if x not in C)
    E={(i,j):det([[T[x][y]for y in (*C,j)] for x in (*R,i)])for i,j in product(S1,S2)}
    return R,C,D,E
if __name__=='__main__':
    for k in (5,6):
        for S in combinations(range(6),k):
            out=Schur(S,k-3)
            if out is None:print(S,'NO CUT');continue
            R,C,D,E=out
            print(S,'pivot',R,C,fmt(D))
            for (i,j),P in E.items():print(i,j,fmt(P))

