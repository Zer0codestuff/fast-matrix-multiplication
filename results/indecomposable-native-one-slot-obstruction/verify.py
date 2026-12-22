from operator import xor
from collections import Counter
from fractions import Fraction
from itertools import product,combinations_with_replacement as cwr
from math import gcd,prod
from functools import reduce
from json import load,dumps
from pathlib import Path
import sys
n=17
I={d:list(cwr(range(n),d)) for d in range(6)}
ids={d:{u:k for k,u in enumerate(a)} for d,a in I.items()}
base=Path(__file__).resolve().parent
cloud=load((base/'clouds.json').open())
W3=[1,2]*n+[1,1,1]
WQ=[1,-1]*n+[1,1,-2]
P3=list(zip(*cloud['ternary']['points_mod3']))
P2=cloud['binary']['points']; L=cloud['binary']['infinity_point'];W2=[1]*36
assert len(W3)==37 and len(P2)==36 and len(L)==n and any(L)
def m4(a,b):
    if not(a and b):return 0
    if a==1:return b
    if b==1:return a
    return (3 if a==2 else 2) if a==b else 1
def frob(x):return m4(x,x)
def valm4(row,mon):return reduce(m4,(row[i] for i in mon),1)
def field_mom(mode):
    W= W2 if mode==2 else W3 if mode==3 else WQ
    if mode==0:
        X=[[int(j in (2*i,2*i+1)) for j in range(37)] for i in range(n)]
        den=1
        for unlifted in cloud['ternary']['reflections']:
            v=[2*x for x in unlifted[:-1]]+[sum(w*x for w,x in zip(WQ,unlifted[:-1]))]
            assert sum(w*a for w,a in zip(WQ,v))==0
            c=sum(w*a*a for w,a in zip(WQ,v))
            assert c%3
            den*=c
            for i,y in enumerate(X):
                d=2*sum(w*a*b for w,a,b in zip(WQ,v,y))
                X[i]=[c*a-d*b for a,b in zip(y,v)]
            g=reduce(gcd,(den,*(a for y in X for a in y)))
            den//=g;X=[[z//g for z in row] for row in X]
        assert all(X[i][j]*pow(den,-1,3)%3==P3[i][j] for i in range(n) for j in range(37))
        # Integer points X are obtained from the rational normalized points by
        # one common nonzero coordinate scaling, preserving all constraints.
        points=list(zip(*X))
        return points,W,lambda u:sum(w*prod(row[i] for i in u) for w,row in zip(W,points))
    if mode==3:
        points=list(zip(*P3))
        return points,W,lambda u:sum(w*prod(row[i] for i in u) for w,row in zip(W,points))%3
    return P2,W2,lambda u: (sum(prod(row[i] for i in u) for row in P2) + (prod(L[i] for i in u) if len(u)==3 else 0))%2

def rref(A,p):
    A=[[x%p for x in r] if p else list(map(Fraction,r)) for r in A]
    P=[]
    for i in range(len(A[0])):
        j=len(P); t=next((k for k in range(j,len(A)) if A[k][i]),None)
        if t==None:continue
        A[j],A[t]=A[t],A[j]
        b=A[j][i]; inv=pow(b,-1,p) if p else 1/b
        A[j]=[(x*inv)%p if p else x*inv for x in A[j]]
        for k,r in enumerate(A):
            if k!=j and r[i]:
                z=r[i];A[k]=[(a-z*b)%p if p else a-z*b for a,b in zip(r,A[j])]
        P.append(i)
        if len(P)==len(A):break
    return P,A

mode=int(sys.argv[1])
points,weights,mom=field_mom(mode)
assert len(points)==len(weights)==(36 if mode==2 else 37)
assert all(mom(u)==0 for k in range(3) for u in I[k])
F={u:mom(u) for u in I[3]}
def f(u):return F[tuple(sorted(u))]
H=[[f((i,)+u) for u in I[2]] for i in range(n)]
if len(sys.argv)>2 and sys.argv[2]=='rank':
    assert mode in (2,3)
    p=mode
    pv,X=rref(H,p); assert len(pv)==n
    C=[]
    for k,u in enumerate(I[2]):
        if k not in pv:C.append({u:1}|{I[2][q]:(-X[j][k])%p for j,q in enumerate(pv) if X[j][k]})
    D=[[sum(f(u[:j]+u[j+1:]) for j,z in enumerate(u) if z==i)%p for i in range(n)] for u in I[4]]
    assert len(rref(D,p)[0])==n
    out=sys.stdout.write
    def row(dic):
        z=[f'{j} {w%p}' for j,w in dic.items() if w%p]
        out(str(len(z))+' '+' '.join(z)+'\n')
    def begin(cols,rank):out(f'{cols} {rank}\n')
    def end():out('-1\n')
    begin(n*n,n*n)
    for u in I[3]:
        a=Counter()
        for j,b in enumerate(u):
            for i in range(n):a[n*b+i]+=f(u[:j]+(i,)+u[j+1:])
        a[n*n]=-f(u)
        row({j-1:w for j,w in a.items() if j})
    end()
    begin(n,n)
    for c in C:
      for i in range(n):
        v=Counter()
        for (a,b),w in c.items():
            if a==i:v[b]+=w
            if b==i:v[a]+=w
        row(v)
    end()
    begin(n*n,n*n)
    for u in I[5]:
        h=u[0]; a=D[ids[4][u[1:]]]
        for j in sorted(set(u[1:])-{h}):
            k=u.index(j); b=D[ids[4][u[:k]+u[k+1:]]]
            row({n*h+i:-x for i,x in enumerate(a)}|{n*j+i:x for i,x in enumerate(b)})
    end()
    begin(len(I[4]),len(I[4])-n)
    for A,B in cwr(C,2):
        Q=Counter()
        for u,x in A.items():
            for v,y in B.items():Q[ids[4][tuple(sorted(u+v))]]+=x*y
        row(Q)
    end()
    sys.exit()

pp=mode or 3
if mode==2:
    L2=[prod(L[j] for j in u) for u in I[2]]
    Haff=[[x^L[i]*y for x,y in zip(row,L2)] for i,row in enumerate(H)]
    assert len(rref(Haff,2)[0])==n
    assert all(Haff[i][j]==0 for i in range(n) for j,u in enumerate(I[2]) if u[0]==u[1])
    HW=H+[L2]
else:
    HW=H
R=len(HW)
pv,_=rref(HW,pp)
assert len(pv)==R
HB=[[r[i] for i in pv]+[int(j==h) for h in range(R)] for j,r in enumerate(HW)]
ip,inverse=rref(HB,mode)
assert ip==list(range(R))
invf=lambda a:pow(a,-1,mode) if mode else Fraction(1,a)
z=next(u for u in I[3] if ((f(u)+prod(L[j] for j in u))%2 if mode==2 else f(u)%pp))
B=[{():1}]+[{(i,):1} for i in range(n)]
B+=[{I[2][u]:inverse[k][R+j] for k,u in enumerate(pv)} for j in range(n)]
socle={z:1 if mode==2 else invf(f(z))}
if mode==2 and prod(L[j] for j in z):
    ell_idx=L.index(1)
    socle[(ell_idx,)*3]=1
if mode==2:
    assert all(sum(x*prod(L[j] for j in u) for u,x in b.items())%2==0 for b in B[n+1:]+[socle])
    assert sum(x*f(u) for u,x in socle.items())%2==1
B+=[socle]
degrees=[0]+[1]*n+[2]*n+[3]
def ev(b,point):
    if mode==2:return sum(c*prod(point[i] for i in u) for u,c in b.items())%2
    s=sum(c*prod(point[i] for i in u) for u,c in b.items())
    return s%mode if mode else s
V=[[ev(b,pt) for pt in points] for b in B]
count=0
for i,j,k in product(range(len(B)),repeat=3):
    d=degrees[i]+degrees[j]+degrees[k]
    if d>3:continue
    rhs=0
    if d==3:
        a,b,c=sorted((i,j,k))
        if (a,b,c)==(0,0,2*n+1):rhs=1
        elif a==0 and 1<=b<=n<c<=2*n:rhs=int(c-b==n)
        elif 1<=a<=b<=c<=n:rhs=f((a-1,b-1,c-1))
    seq=zip(weights,V[i],V[j],V[k])
    got=sum(prod(q) for q in seq)
    if mode==2 and all(1<=x<=n for x in (i,j,k)):
        got+=L[i-1]*L[j-1]*L[k-1]
    if mode:got%=mode
    assert got==rhs
    count+=1
print(dumps(dict(field=mode or 'Q',geometric_slots=37,native_slots=37,
                 cubic_dimension=n,ordered_window_positions=count,ambient_ordered_positions=36**3,
                 vanishing_moments=sum(len(I[k]) for k in range(3))),sort_keys=True))
