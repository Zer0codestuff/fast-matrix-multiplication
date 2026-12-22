from itertools import combinations
from fractions import Fraction
from random import Random

def make(w):
    b=w//2; C=[set(S) for S in combinations(range(w),b)]
    if not w%2:C=[S for S in C if 0 in S]
    m=len(C)
    Z=[sum((i in S)<<j for j,S in enumerate(C)) for i in range(w)]
    D={int.bit_count(a^b) for a,b in combinations(Z,2)}
    assert len(D)==1
    t=m-next(iter(D))
    assert Fraction(t,m)==1-Fraction(2*(w//2)*(w-w//2),w*(w-1))
    return m,t,Z
def chi(q,z):return (-1)**int.bit_count(q&z)
def signs(s,S,T,C):
    z=sum((v in S)<<j for j,v in enumerate(sorted(T)))
    mask=(1<<s)-1
    return tuple(chi(mask^c,z) for c in C),tuple(chi(c,z) for c in C)
def checks(w):
    m,t,C=make(w)
    r=Random(w+976)
    for s in sorted({t+1,min(t+2,m),m}):
        mask=(1<<s)-1
        Z=[x&mask for x in C]
        assert len(set(Z))==w
        assert all(int.bit_count(mask^a^b)<=t for a,b in combinations(Z,2))
        for z in range(1<<s) if s<=12 else [r.getrandbits(s) for j in range(1000)]:
            A=[chi(mask^a,z) for a in Z]
            B=[chi(b,z) for b in Z]
            assert all(A[i]*B[j]==chi(mask^Z[i]^Z[j],z) for i in range(w) for j in range(w))
    print(w,m,t,Fraction(t,m),'distance and local checks',flush=True)

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,c):return tuple(x*c for x in a)
def mult(a,b):
    return (a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],
            a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3])
def replay(w):
    m,t,C=make(w)
    n=t+4
    top=frozenset(range(t+2))
    posts={top}|{frozenset(s) for s in combinations(top,t+1)}|{frozenset(range(2,t+3))}
    posts=sorted(posts,key=lambda x:(len(x),sorted(x)))
    lo=[frozenset(s) for h in range(t+1) for s in combinations(range(n),h)]
    known=lo+posts
    ix={S:i for i,S in enumerate(known)}
    k=len(posts)
    A=[];B=[]
    for S in known:
        aa=[];bb=[]
        for T in posts:
            a,b=signs(len(T),S,T,C)
            aa.append(a);bb.append(b)
        A.append(aa);B.append(bb)
    W=[]
    for T in posts:
        row=[Fraction(0)]*len(known)
        for U in posts:
            if T<=U:
                fix=Fraction((-1)**(len(U)-len(T)),(-2)**len(U))
                for h in range(len(U)+1):
                    for S in combinations(U,h):
                        row[ix[frozenset(S)]]+=fix*(-1)**(len(U)-h)
        W.append(row)
    for i,wi in enumerate(W):
        for j in range(k):
            for l in range(w):
                for h in range(w):
                    assert sum(wi[t]*A[t][j][l]*B[t][j][h] for t in range(len(known)))==int(i==j and l==h)
    r=Random(976*w)
    X=[[tuple(r.randrange(-5,6) for i in range(4)) for l in range(w)] for j in range(k)]
    Y=[[tuple(r.randrange(-5,6) for i in range(4)) for l in range(w)] for j in range(k)]
    def total(xs):
        a=(0,0,0,0)
        for x in xs:a=add(a,x)
        return a
    bank={(i,l,j,h):mult(X[i][l],Y[j][h]) for i in range(k) for j in range(k) if i!=j for l in range(w) for h in range(w)}
    clean=[]
    for aa,bb in zip(A,B):
        pregA=total(scale(X[i][l],aa[i][l]) for i in range(k) for l in range(w))
        pregB=total(scale(Y[j][h],bb[j][h]) for j in range(k) for h in range(w))
        cr=total(scale(x,aa[i][l]*bb[j][h]) for (i,l,j,h),x in bank.items())
        clean.append(add(mult(pregA,pregB),scale(cr,-1)))
    for i,wi in enumerate(W):
        assert total(scale(x,c) for x,c in zip(clean,wi))==total(mult(a,b) for a,b in zip(X[i],Y[i]))
    print('ordered tests',w,len(known),'gates',k,'outputs',len(bank),'literal bank entries',flush=True)
if __name__=='__main__':
    for w in range(3,13):checks(w)
    for w in (5,6):replay(w)
