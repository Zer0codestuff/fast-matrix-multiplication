"""Standard ordered 2×2 bilinear formula and elementary exact linear algebra."""
from fractions import Fraction as F
import itertools,math
U=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
V=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
W=[[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]
D=[[[a*b for b in v] for a in u] for u,v in zip(U,V)]
def mm(u,v):
    return [[sum(a*b for a,b in zip(r,c)) for c in zip(*v)] for r in u]
def tr(u):return list(map(list,zip(*u)))
def det3(a):
    x,y,z=a
    return sum(x[i]*(y[(i+1)%3]*z[(i+2)%3]-y[(i+2)%3]*z[(i+1)%3]) for i in range(3))
def red(M,n):
    a=[[F(x) for x in t] for t in M];p=[];j=0
    for i in range(n):
        k=next((k for k in range(j,len(a)) if a[k][i]),None)
        if k is None:continue
        a[k],a[j]=a[j],a[k];v=a[j][i];a[j]=[x/v for x in a[j]]
        for k,r in enumerate(a):
            if k!=j and (v:=r[i]):a[k]=[x-v*y for x,y in zip(r,a[j])]
        p.append(i);j+=1
        if j==len(a):break
    return a,p
def null(M,n):
    a,p=red(M,n);b=[]
    for j in range(n):
        if j in p:continue
        r=[F(0)]*n;r[j]=1
        for k,v in enumerate(p):r[v]=-a[k][j]
        b.append(r)
    return b
def rank(m):return len(red(m,len(m[0]))[1])
def inv(x):
    n=len(x);y,p=red([r+[int(i==j) for j in range(n)] for i,r in enumerate(x)],n);assert len(p)==n
    return [r[n:] for r in y]
def integer_row(t):
    g=math.gcd(*(int(x*math.lcm(*(F(z).denominator for z in t))) for x in t))
    if not g:return tuple(map(int,t))
    d=math.lcm(*(F(x).denominator for x in t));sgn=1 if next(x for x in t if x)>0 else -1
    return tuple(int(x*d)*sgn//g for x in t)
def matrix(x):
    return [[sum(t*D[i][a][b] for i,t in enumerate(x)) for b in range(4)] for a in range(4)]
def proper_space(u,v):
    ue=[sum(a*b for a,b in zip(u,t)) for t in U];ve=[sum(a*b for a,b in zip(v,t)) for t in V]
    return [[x*r[j] for x,r in zip(ue,V)] for j in range(4)]+[[x*r[j] for x,r in zip(ve,U)] for j in range(4)]
def good(x,y):return all(a*d-b*c for (a,b),(c,d) in itertools.combinations(zip(x,y),2))
def combinations_dirs():
    return [x for x in itertools.product((-1,0,1),repeat=4) if next((a for a in x if a),-1)==1]
