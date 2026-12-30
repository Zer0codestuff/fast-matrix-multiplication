from fractions import Fraction as F
from itertools import product, combinations
from math import comb,isqrt
from collections import Counter
import json
C=Counter()
def ck(key,x):
    assert x,key
    C[key]+=1
def subsets(n):
    return [frozenset(i for i in range(n) if m>>i&1) for m in range(1<<n)]
def cells(H,w,Z):
    z=sorted(Z); out={}
    for h,v in zip(H,w):
        out.setdefault(tuple(h[i] for i in z),[]).append((h,v))
    return list(out.values())
def W(H,w,Z):
    return sum(max(v for h,v in c) for c in cells(H,w,Z))
def potential(H,w,n,P):
    return sum(p*W(H,w,S) for S,p in zip(subsets(n),P))
def audit(H,w,D,M,z):
    n=len(D); SS=subsets(n); r=M/(1+M); c=1-z
    P=[sum(((-1)**(len(S)-len(U))*(1-r)/(1-r*sum(D[i] for i in U)) for U in SS if U<=S),F(0)) for S in SS]
    ck('geometric set weights',(sum(P)==1 and min(P)>=0))
    V=potential(H,w,n,P); Q=F(0)
    for x in range(n):
        acts=[F(0)]*3; du=F(0)
        for S,p in zip(SS,P):
            for C0 in cells(H,w,S):
                u=[max((v for h,v in C0 if h[x]==b),default=F(0)) for b in (0,1)]
                b0=int(u[1]>u[0]); top=u[b0]; bot=u[1-b0]; a=min(F(1),(top-bot)/(c*top))
                ck('cell abstention bound',1-a<=bot/top)
                mass=p*top/V; acts[b0]+=mass*a; acts[2]+=mass*(1-a)
                du+=p*bot
                ck('trace split cell',sum(u)-top==bot)
        ck('action distribution',sum(acts)==1 and min(acts)>=0)
        ck('duplication bound',acts[2]*V<=du)
        ck('literal tuple extension', du==sum(p*(W(H,w,S|{x})-W(H,w,S)) for S,p in zip(SS,P)))
        Q+=D[x]*du
        for ell in product((0,1,2),repeat=2):
            # z is a rational square; half-unit losses have rational update.
            root=F(isqrt(z.numerator),isqrt(z.denominator))
            w2=[v*root**ell[h[x]] for h,v in zip(H,w)]
            V2=potential(H,w2,n,P)
            loss=(acts[0]*ell[0]+acts[1]*ell[1])/2
            ck('weighted loss decrement',c*V*loss<=V-V2)
            if acts[2]<=F(1,4):
                ck('censored normalization',c*F(3,4)*V*loss/(1-acts[2])<=V-V2)
            ck('best comparator potential',V2>=max(w2))
    ck('geometric duplication identity',Q==(1-r)/r*(V-max(w)))
    ck('clean duplicate average',Q<=V/M)
# Exhaust all nonempty classes of 3 binary points, diverse rational weights, measures.
n=3; H0=list(product((0,1),repeat=n))
for mask in range(1,1<<len(H0)):
    H=[h for i,h in enumerate(H0) if mask>>i&1]
    d=max(len(S) for S in subsets(n) if len({tuple(h[i] for i in sorted(S)) for h in H})==1<<len(S))
    for D in ((F(1,3),)*3,(F(1,2),F(1,3),F(1,6)),(F(0),F(1,2),F(1,2))):
        for M in (F(1,2),F(3)):
            # test both uniform and heterogeneous weighted maxima, all exact.
            for w in ([F(1)]*len(H),[F(j+1,len(H)) for j in range(len(H))]):
                P=[sum(((-1)**(len(S)-len(U))/(1+M*(1-sum(D[i] for i in U))) for U in subsets(n) if U<=S),F(0)) for S in subsets(n)]
                if all(v==1 for v in w):
                    ck('Sauer geometric growth',potential(H,w,n,P)<=(1+M)**d)
                audit(H,w,D,M,F(9,16))
# Lower-law finite tree geometry + exact likelihood variation.
for L in range(1,8):
    N=(1<<L)-1; leaves=set()
    for a in range(N+1):
        lo,hi=0,N; seq=[]
        for _ in range(L):
            p=(lo+hi+1)//2
            bit=int(p<=a); seq.append(bit)
            if bit: lo=p
            else: hi=p-1
        ck('unique threshold leaf',lo==hi==a)
        leaves.add(tuple(seq))
    ck('independent fair directions',len(leaves)==1<<L)
    for d in range(1,7):
        clean=F(1,2*d*N); inject=F(1,2*d)
        ck('clean flag posterior',clean/(clean+inject)==F(1,N+1))
        p=clean+inject
        for n in range(1,14):
            kmax=isqrt((n+d-1)//d-1)+1
            eps=F(1,16*kmax)
            ck('bit information guard',32*eps*eps*n/d<=F(1,8))
            u=F(1,2)+eps; tv=F(0)
            for k in range(n+1):
                mass=comb(n,k)*p**k*(1-p)**(n-k)
                a=[comb(k,j)*u**j*(1-u)**(k-j) for j in range(k+1)]
                b=list(reversed(a))
                ck('binomial mass',sum(a)==sum(b)==1)
                tv+=mass*sum(abs(x-y) for x,y in zip(a,b))/2
            ck('literal history variation',tv<=F(1,4))
            ck('Bayes error floor',(1-tv)/2>=F(3,8))
print(json.dumps({'controls':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
