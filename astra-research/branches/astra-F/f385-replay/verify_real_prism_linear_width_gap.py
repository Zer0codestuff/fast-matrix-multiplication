from itertools import product
from fractions import Fraction as F
from pathlib import Path
import random,json
rnd=random.Random(385)

def rank(Z):
    A=[list(map(F,b))for b in Z]
    if not A:return 0
    z=0
    for j in range(len(A[0])):
        at=next((i for i in range(z,len(A))if A[i][j]),None)
        if at is None:continue
        A[z],A[at]=A[at],A[z]
        u=A[z][j]
        A[z]=[a/u for a in A[z]]
        for k in range(z+1,len(A)):
            u=A[k][j]
            if u:A[k]=[a-u*b for a,b in zip(A[k],A[z])]
        z+=1
        if z==len(A):break
    return z
def mat(n,w,aa,bb,cc,D,E,keep=None):
    if keep is None:keep=[list(range(w))for _ in range(2*n)]
    rows=[(r,i)for r,Z in enumerate(keep)for i in Z]
    def entry(a,b):
        u,i=a;v,j=b
        if u==v:return (D[u]if u<n else E[u-n])[i][j]+int(i==j)*(aa if u<n else bb)
        if (u<n)!=(v<n):return cc*int(u%n==v%n)*int(i==j)
        return (aa if u<n else bb)*int(i==j)
    return [[entry(a,b)for b in rows]for a in rows]
def matS(w):
    A=[[F(0)]*w for _ in range(w)]
    for i in range(w):
        for j in range(i,w):
            A[i][j]=A[j][i]=F(rnd.randrange(-3,4),rnd.randrange(1,4))
    return A
ranktests=0;neg=0
for n in (3,4,5):
    aa,bb,cc=4,1,n+1
    assert cc*cc>F(n*n*aa*bb,4)
    for w in range(1,7):
        for _ in range(7):
            D=[matS(w)for _ in range(n)];E=[matS(w)for _ in range(n)]
            assert rank(mat(n,w,aa,bb,cc,D,E))>=n*w+(3*w+3)//4
            ranktests+=1
            x=[F(rnd.randrange(-3,4))for _ in range(w)]
            if not any(x):x[0]=1
            A=[sum(a*b for a,b in zip(row,x))for row in D[0]]
            B=[-F(bb,aa)*a-n*bb*b for a,b in zip(A,x)]
            target=sum(a*b for a,b in zip(A,B))-cc*cc*sum(a*a for a in x)
            square=-F(bb,aa)*sum((a+F(n*aa,2)*b)**2 for a,b in zip(A,x))-(cc*cc-F(n*n*aa*bb,4))*sum(a*a for a in x)
            assert target==square<0
            neg+=1

deleted=0
for d in product(((),(0,),(1,),(0,1)),repeat=6):
    n,w=3,2
    D=[[[1,0],[0,-1]]for _ in range(n)];E=[[[16,0],[0,-16]]for _ in range(n)]
    delta=2*n*w-sum(len(I)for I in d)
    r=rank(mat(n,w,4,1,4,D,E,d))
    assert delta+r>=n*w+1
    h=sum(len(set(d[i])&set(d[n+i]))for i in range(n))
    rr=delta+r-n*w;rho=r-h;sig=delta+h-n*w
    assert rr==rho+sig and delta<=4*(sig+3*rho)
    deleted+=1
r=dict(status='PASS',full_completion_rank_fixtures=ranktests,exact_negative_square_identities=neg,coordinate_deletion_rank_checks=deleted)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
