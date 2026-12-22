from itertools import product,combinations,permutations

u=(1,1,1,1,0,0)
A=((0,1,0,0,1,1),(1,0,0,1,0,1),(0,0,0,0,1,0),(0,1,0,0,0,0),(1,0,1,0,0,1),(1,1,0,0,1,0))
N=7
one={(0,)*N:1}
v=[{tuple(int(i==j) for i in range(N)):1}for j in range(N)]
zero={}
def add(A,B,s=1):
    C=A.copy()
    for x,k in B.items():
        C[x]=C.get(x,0)+s*k
        if C[x]==0:C.pop(x)
    return C
def prod(A,B):
    C={}
    for (a,e),(b,f) in product(A.items(),B.items()):
        x=tuple(t+u for t,u in zip(a,b))
        C=add(C,{x:e*f})
    return C
def det(M):
    n=len(M);P={}
    for pi in permutations(range(n)):
        q=one
        for i,j in enumerate(pi):q=prod(q,M[i][j])
        s=(-1)**sum(pi[i]>pi[j]for i,j in combinations(range(n),2))
        P=add(P,q,s)
    return P
def fmt(P):
    K=('t','a','b','c','d','e','f')
    S=[]
    for t,b in sorted(P.items(),reverse=True):
        s=''.join(k+('^'+str(e)if e>1 else '') for e,k in zip(t,K)if e)
        S.append(('+' if b>0 else '-')+(str(abs(b)) if (abs(b)>1 or not s) else '')+s)
    return ''.join(S).lstrip('+')or'0'
T=[[v[i+1] if i==j else add(one if A[i][j] else zero,v[0] if u[i] and u[j] else zero,-1) for j in range(6)]for i in range(6)]
def Schur(S,R,C):
    D=det([[T[i][j]for j in C]for i in R])
    S1=tuple(x for x in S if x not in R);S2=tuple(x for x in S if x not in C)
    E={(i,j):det([[T[x][y]for y in (*C,j)] for x in (*R,i)])for i,j in product(S1,S2)}
    return D,E
if __name__=='__main__':
    data=[((0,1,2,3,4),(0,2),(1,4)),((0,1,2,3,5),(0,1),(3,5)),((0,1,2,4,5),(0,1),(4,5)),((0,1,3,4,5),(0,1),(3,5)),((0,2,3,4,5),(0,2),(4,5)),((1,2,3,4,5),(1,2),(4,5)),(tuple(range(6)),(0,1,3),(2,4,5))]
    for S,R,C in data:
        D,E=Schur(S,R,C);print(S,'pivot',R,C,fmt(D))
        for (i,j),P in E.items():print(i,j,fmt(P))

