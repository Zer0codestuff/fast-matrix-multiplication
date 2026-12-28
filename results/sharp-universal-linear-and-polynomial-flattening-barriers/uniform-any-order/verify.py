#!/usr/bin/env python3
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
import json

counts=Counter()
def check(name,value):
    assert value, name
    counts[name]+=1
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cj(a): return (a[0],-a[1])
def sq(a): return a[0]*a[0]+a[1]*a[1]
def gram(V,I):
    # Actual coefficient flattening Gram: exact Gaussian integers.
    I=tuple(I); J=tuple(i for i in range(len(next(iter(V)))) if i not in I)
    banks=defaultdict(list)
    for k,val in V.items():
        banks[tuple(k[j] for j in J)].append((tuple(k[i] for i in I),val))
    G=defaultdict(lambda:(0,0))
    for bank in banks.values():
        for a,x in bank:
            for b,y in bank:
                G[a,b]=add(G[a,b],mul(x,cj(y)))
    return {k:v for k,v in G.items() if v!=(0,0)}
def purity(V,I):
    return sum(map(sq,gram(V,I).values()))
def four(V,d):
    result=(0,0); cells=0
    for (a,wa),(b,wb),(c,wc),(e,we) in product(V.items(),repeat=4):
        if not (a[0]==e[0] and b[0]==c[0] and a[1]==b[1] and c[1]==e[1]):continue
        wick=1
        for j in range(2,d+2):
            wick*=int(a[j]==b[j] and c[j]==e[j])+int(a[j]==e[j] and c[j]==b[j])
        if wick:
            z=mul(mul(wa,cj(wb)),mul(wc,cj(we)))
            result=add(result,(wick*z[0],wick*z[1]))
            cells+=1
    counts['literal nonzero Wick quadruples']+=cells
    check('actual Wick numerator real',result[1]==0)
    return result[0]
def subset_checks():
    phase=[(1,0),(0,1),(-1,0),(0,-1)]
    for d in range(2,7):
      for n in (2,3):
       words=list(product(range(n),repeat=d))
       for R in (2,3):
        for L in (1,2,3):
         for mode in (0,1):
          if mode and R*L>len(words):continue
          V={}
          for a in range(R):
           for l in range(L):
            q=(a+l)%R
            word=words[l if not mode else R*l+a]
            idx=(a,q)+word
            assert idx not in V
            V[idx]=phase[(a+2*l+mode)%4]
          fullmask=(1<<d)-1
          N=sum(map(sq,V.values()))
          check('actual coefficient Gram trace',N==R*L)
          for j in (0,1):
            check('actual exactly maximally mixed marginal',gram(V,[j])=={((i,),(i,)):(L,0) for i in range(R)})
          f={}; g={}; lp=0; fq=0
          for mask in range(1<<d):
            T=[i+2 for i in range(d) if mask>>i&1]
            A=purity(V,[0]+T); B=purity(V,[1]+T)
            cp=purity(V,[1]+[i+2 for i in range(d) if not(mask>>i&1)])
            check('literal complementary pure-state purity',A==cp)
            f[mask]=F(R*(A+B),2*N*N)
            g[mask]=f[mask]/n**len(T)
            check('literal inclusion moment in unit interval',0<=g[mask]<=1)
            lp+=A;fq+=B
          check('actual normalization moment',f[0]==1 and f[fullmask]==1)
          for mask in range(1<<d):
            check('literal f complement symmetry',f[mask]==f[fullmask^mask])
          prob={}
          for mask in range(1<<d):
            prob[mask]=sum((-1)**((u^mask).bit_count())*g[u] for u in range(1<<d) if u&mask==mask)
            check('actual Mobius probability nonnegative',prob[mask]>=0)
          check('actual normalized joint subset law',sum(prob.values())==1)
          for mask in range(1<<d):
            check('actual subset law reproduces every inclusion moment',g[mask]==sum(q for u,q in prob.items() if u&mask==mask))
          fsum=[sum(v for mask,v in f.items() if mask.bit_count()==k) for k in range(d+1)]
          pp=[sum(v for mask,v in prob.items() if mask.bit_count()==k) for k in range(d+1)]
          for k in range(d+1):
            check('literal reciprocal polynomial coefficient identity',fsum[k]==n**k*sum(C(j,k)*pp[j] for j in range(d+1)))
          check('actual probability objective',sum(fsum)==sum((n+1)**k*pp[k] for k in range(d+1)))
          check('actual fourth moment numerator expectation',lp==fq and F(R*lp,N*N)==sum(fsum))
          check('literal Wick expansion matches reduced purities',four(V,d)==lp)
          counts['physical sparse coefficient tensors']+=1

def inv(A):
    n=len(A)
    B=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        k=next(i for i in range(j,n) if B[i][j])
        B[j],B[k]=B[k],B[j]
        b=B[j][j];B[j]=[v/b for v in B[j]]
        for i in range(n):
            if i==j:continue
            t=B[i][j]
            if t:B[i]=[x-t*y for x,y in zip(B[i],B[j])]
    return [row[n:] for row in B]
def norminf(A):return max(sum(abs(x) for x in row) for row in A)
def sub(A,B):return [[x-y for x,y in zip(r,s)] for r,s in zip(A,B)]
def rowmul(v,A):return [sum(x*row[j] for x,row in zip(v,A)) for j in range(len(A))]
def conv(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def dual_checks():
    for d in range(2,19):
        m=d//2
        thresh=32*(m+1)**3*2**(d+2*m)
        A0=[[F(i==0) for i in range(m+1)]]
        for j in range(m):
            A0.append([F((-1)**(i-j)*C(i,j)) if i>=j else F(0) for i in range(m+1)])
        A0inv=inv(A0); K0=(m+1)*2**m
        for i in range(m+1):
            check('exact unperturbed inverse first column',A0inv[i][0]==C(m,i))
            for j in range(m):
                check('exact unperturbed inverse binomial entry',A0inv[i][j+1]==C(j,i)-C(m,i))
        check('exact norm bound unperturbed inverse',norminf(A0inv)<=K0)
        for n in (thresh,thresh+1,2*thresh+3):
            A=[A0[0][:]]
            for j in range(m):
                row=[]
                for i in range(m+1):
                    extra=F((-1)**(d-i-j)*C(d-i,j),n**(d-2*i)) if 2*i<d else F(0)
                    row.append(A0[j+1][i]+extra)
                A.append(row)
            E0=F((m+1)*2**d,n);delta=K0*E0
            check('actual matrix perturbation bound',norminf(sub(A,A0))<=E0 and delta<=F(1,2))
            AI=inv(A)
            check('actual inverse norm bound',norminf(AI)<=2*K0)
            check('actual Neumann inverse difference bound',norminf(sub(AI,A0inv))<=2*K0*delta)
            v=[F(1 if i==m else (2 if d%2==0 else 1),n**(m-i)) for i in range(m+1)]
            check('actual normalized objective row bound',sum(abs(x-int(i==m)) for i,x in enumerate(v))<=F(4,n))
            dual=rowmul(v,AI)
            check('actual strict dual distance',sum(abs(x-(1 if j==0 else -1)) for j,x in enumerate(dual))<=F(10*(m+1)**3*2**(d+2*m),n)<F(1,2))
            for j in range(1,m+1):
                check('actual negative exact LP dual coefficient',dual[j]<0)
            star=[F(1)]
            for j in range(m):star=conv(star,[F(1),F(n)+F(1,n),F(1)])
            if d%2:star=conv(star,[F(1),F(1)])
            check('literal extremal degree and reciprocity',len(star)==d+1 and star==star[::-1] and star[0]==1)
            pol=[sum(star[i]*F((-1)**(i-j)*C(i,j),n**i) for i in range(j,d+1)) for j in range(d+1)]
            check('literal P extremal low coefficients zero',all(x==0 for x in pol[:m]))
            for x in pol:check('literal P extremal coefficient nonnegative',x>=0)
            check('literal P normalization',sum(pol)==1)
            obj=sum(star)/((2 if d%2 else 1)*n**m)
            check('actual dual certificate equality on feasible extremal',obj==dual[0])
            potency=F(n**d,(n+1)**d)*sum(star)
            check('literal parity maximum',potency==(n**m if d%2==0 else F(2*n**(m+1),n+1)))
            counts['exact rational threshold dimension pairs']+=1

def rankmod(A,p):
    A=[list(map(lambda x:x%p,row)) for row in A]
    a=len(A);b=len(A[0]);i=0
    for j in range(b):
        k=next((k for k in range(i,a) if A[k][j]),None)
        if k is None:continue
        A[i],A[k]=A[k],A[i]
        Q=pow(A[i][j],-1,p)
        A[i]=[(x*Q)%p for x in A[i]]
        for k in range(i+1,a):
            t=A[k][j]
            if t:A[k]=[(x-t*y)%p for x,y in zip(A[k],A[i])]
        i+=1
        if i==a:break
    return i
def koszul_checks():
    for n in (3,5,7):
        p=(n-1)//2; prime=1009
        Is=list(combinations(range(n),p)); Js=list(combinations(range(n),p+1))
        cols={(I,k):j for j,(I,k) in enumerate(product(Is,range(n)))}
        rows={(J,c):j for j,(J,c) in enumerate(product(Js,range(n)))}
        A=[[0]*len(cols) for _ in rows]
        for I,k in cols:
            for i in range(n):
                if i in I:continue
                J=tuple(sorted(I+(i,)));sign=(-1)**sum(j<i for j in I);u=i+1
                for c in range(n):
                    if c<p+1: val=pow(u,c+k,prime)
                    else: val=k*pow(u,c-(p+1)+k-1,prime) if k else 0
                    A[rows[J,c]][cols[I,k]]=(sign*val)%prime
                    counts['literal Koszul entries']+=1
        check('actual central Koszul witness full rank modulo 1009',rankmod(A,prime)==len(cols)==len(rows))
        check('literal central potency exact rational',F(len(cols),C(n-1,p))==F(2*n*n,n+1))
if __name__=='__main__':
    subset_checks();dual_checks();koszul_checks()
    print(json.dumps({'checks':dict(sorted(counts.items())),'result':'PASS','total':sum(counts.values())},sort_keys=True,indent=2))
