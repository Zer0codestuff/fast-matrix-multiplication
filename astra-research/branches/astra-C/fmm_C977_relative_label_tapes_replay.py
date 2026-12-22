from fractions import Fraction as F
from random import Random

def matplus(a,b):return tuple(x+y for x,y in zip(a,b))
def matpro(a,b):return (a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3])
def scale(a,s):return tuple(s*x for x in a)
def total(xs):
    a=(0,0,0,0)
    for x in xs:a=matplus(a,x)
    return a
def direct(X,Y,target):
    return total(matpro(a,b) for a,b in zip(X[target],Y[target]))
def gate(X,Y,spec):
    terms=[]
    for i,(l,c) in spec.items():
        terms.append((i,l,c))
    A=total(scale(X[i][l],c) for i,l,c in terms)
    B=total(Y[j][h] for j,h,d in terms)
    bank={}
    for i,l,c in terms:
        for j,h,d in terms:
            if i!=j:bank[i,l,j,h]=scale(matpro(X[i][l],Y[j][h]),c)
    out=matplus(matpro(A,B),scale(total(bank.values()),-1))
    assert out==total(scale(matpro(X[i][l],Y[i][l]),c) for i,l,c in terms)
    return out,set(bank)

def grid(m,n):
    r=Random(977)
    pairs=[(x,y) for x in range(m) for y in range(n)]
    X={i:[tuple(r.randrange(-4,5) for _ in range(4)) for a in range(3)] for i in pairs}
    Y={i:[tuple(r.randrange(-4,5) for _ in range(4)) for a in range(3)] for i in pairs}
    outs={};bank=set()
    for x,y in pairs:
        spec={(i,j):(0,-1) for i,j in pairs if i==x and j!=y}
        spec.update({(i,j):(1,-1) for i,j in pairs if j==y and i!=x})
        spec[x,y]=(2,1)
        outs[x,y],u=gate(X,Y,spec);bank|=u
    rows={};cols={}
    for x in range(m):
        rows[x],u=gate(X,Y,{(x,j):(0,1) for j in range(n)})
        assert u<=bank
    for y in range(n):
        cols[y],u=gate(X,Y,{(i,y):(1,1) for i in range(m)})
        assert u<=bank
    for x,y in pairs:assert total((outs[x,y],rows[x],cols[y]))==direct(X,Y,(x,y))
    I,J={0,1},{0,1}
    hs={}
    for i,j in pairs:
        if i in I and j in J:hs[i,j]=(2,-1)
        elif i in I:hs[i,j]=(0,1)
        elif j in J:hs[i,j]=(1,1)
    H,_=gate(X,Y,hs)
    dr={x:gate(X,Y,{**{(x,j):(0,1) for j in range(n)},**{(0,j):(0,-1) for j in range(n)}})[0] for x in range(1,m)}
    dc={y:gate(X,Y,{**{(i,y):(1,1) for i in range(m)},**{(i,0):(1,-1) for i in range(m)}})[0] for y in range(1,n)}
    dr[0]=dc[0]=(0,0,0,0)
    anchor=scale(total((scale(total([H]+[outs[i,j] for i in I for j in J]),-1),scale(dr[1],-1),scale(dc[1],-1))),F(1,2))
    for x,y in pairs:assert total((outs[x,y],anchor,dr[x],dc[y]))==direct(X,Y,(x,y))
    print('grid',m,n,'q+m+n and q+m+n-1 pass;',len(bank),'shared literal bank keys')

def solve(M,V):
    A=[list(map(F,ms))+list(v) for ms,v in zip(M,V)];n=len(M)
    for i in range(n):
        j=next(j for j in range(i,n) if A[j][i])
        A[i],A[j]=A[j],A[i]
        p=A[i][i];A[i]=[x/p for x in A[i]]
        for j in range(n):
            if j==i:continue
            u=A[j][i]
            A[j]=[x-u*y for x,y in zip(A[j],A[i])]
    return [A[i][n:] for i in range(n)]
def difference():
    R=range(16);S=(5,7,10,11,13,14)
    def C(u,s):return (-1)**((u&s).bit_count()%2)
    def fg(u):
        K=sum(C(u,s) for s in S)
        return F(K+2*C(u,5),8),F(K-2*C(u,5),4)
    for u in R:
        a,b=fg(u);assert a*b==int(not u)
    Hs=[(1,2,3,4,5,8),(0,6,7,9,10,11)]
    r=Random(1977)
    X={i:[tuple(r.randrange(-4,5) for _ in range(4)) for a in range(3)] for i in R}
    Y={i:[tuple(r.randrange(-4,5) for _ in range(4)) for a in range(3)] for i in R}
    for helper,T in zip(Hs,[set(R)-set(Hs[0]),set(Hs[0])]):
        clean={}
        for t in T|set(helper):
            spec={}
            for i in T:
                if i==t:spec[i]=(2,1)
                else:
                    a,b=fg(i^t)
                    if a:spec[i]=(0,-a)
                    if b:spec[i]=(1,-b)
            clean[t],_=gate(X,Y,spec)
        coeff=solve([[C(t,s) for s in S] for t in helper],[clean[t] for t in helper])
        for t in T:
            R0=total(scale(a,C(t,s)) for a,s in zip(coeff,S))
            assert matplus(clean[t],scale(R0,-1))==direct(X,Y,t)
    print('difference set Fourier helper dimensions 6/6, all 16 outputs pass')
if __name__=='__main__':
    grid(4,4)
    grid(5,7)
    difference()
