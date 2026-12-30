from fractions import Fraction as F
from collections import Counter
from math import comb,isqrt
from itertools import product
import json
C=Counter()
def ck(k,v):
    assert v,k
    C[k]+=1
for L in range(1,9):
    N=(1<<L)-1; paths={}
    for a in range(N+1):
        lo,hi=0,N; bis=[]; piv=[]
        while lo<hi:
            m=(lo+hi+1)//2
            b=int(m<=a)
            piv.append(m); bis.append(b)
            if b:lo=m
            else:hi=m-1
        ck('threshold leaf',lo==hi==a and len(bis)==L)
        paths[tuple(bis)]=piv
    ck('all directions uniform',len(paths)==1<<L)
    for j in range(L):
        for pre in product((0,1),repeat=j):
            others=[p[j] for b,p in paths.items() if b[:j]==pre]
            ck('current pivot independent of current bit',len(set(others))==1 and len(others)==1<<(L-j))
    for absrows in product(range(3),repeat=L):
        ck('hidden clean row charge',sum(F(a,L) for a in absrows)==F(sum(absrows),L))
for d in range(1,9):
    for n in range(1,21):
        k=max(1,isqrt((n+d-1)//d-1)+1)
        eps=F(1,16*k); x=F(1,d); p=F(1,2)+eps
        ck('KL guard',32*eps*eps*n/d<=F(1,8))
        tv=F(0)
        for t in range(n+1):
            wt=comb(n,t)*x**t*(1-x)**(n-t)
            a=[comb(t,j)*p**j*(1-p)**(t-j) for j in range(t+1)]
            tv+=wt*sum(abs(a[j]-a[-1-j]) for j in range(t+1))/2
        ck('exact Bayes error',(1-tv)/2>=F(3,8))
for T in range(16,501):
    for a in range(T//16+1):
        L=max(1,T//(16*max(a,1))); n=T//L
        ck('phase integers',1<=L<=T and n*L>=F(T,2) and L*a<=F(T,16) and n<=32*max(a,1))
for m in range(1,3000):
    s=1; total=0
    while total<m:
        ck('started epoch size',s<=m)
        total+=s
        s*=2
    ck('padding nonnegative length',total>=m and total-m<s//2)
print(json.dumps({'controls':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
