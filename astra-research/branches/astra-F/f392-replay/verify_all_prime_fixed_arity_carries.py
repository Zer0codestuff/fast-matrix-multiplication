from collections import Counter
from itertools import product
from pathlib import Path
import json

root=Path(__file__).parent.parent; exact={}
exec((root/'f389-replay/verify_multiway_prime_profile_compiler.py').read_text().split('case=[]; exch=0;')[0],exact)
rank=exact['rank']
def smallprime(x):return x>=2 and all(x%d for d in range(2,int(x**.5)+1))
def inventory(p,n):
    r=next(i for i in range(p+1,2*p+1) if smallprime(i))
    C=p*n+1;a=[2*r*j+(j*j)%r for j in range(p+1)]
    H=C*a[-1]+(n-1)*p;w=1
    while w<=2*H:w*=p
    S=[(0,)]+[tuple(C*x+i*j for j,x in enumerate(a)) for i in range(1,n)]
    dd=[(x-y)%w for B in S for x in B for y in B if x!=y]
    assert len(dd)==len(set(dd))
    return w,S
def mul(A,B,p,w):
    out={}
    for i,x in A.items():
        for j,y in B.items():
            z=(i+j)%w;out[z]=(out.get(z,0)+x*y)%p
    return {i:x for i,x in out.items() if x}
def power(A,k,p,w):
    Z={0:1}
    while k:
        if k&1:Z=mul(A,Z,p,w)
        k//=2
        if k:A=mul(A,A,p,w)
    return Z
def test(p,n,w,S,full=False):
    K={}
    exact_carries=0;linear_contacts=0
    for i,B in enumerate(S):
        # Independent sparse Frobenius expansion in the cyclic group algebra.
        W=1;A=Counter(B)
        while W<w:
            F=Counter()
            for a,x in A.items():F[(p*a)%w]+=pow(x,p,p)
            A={a:x%p for a,x in F.items() if x%p}
            W*=p
        assert A=={0:1}
        if full:
            A={a:1 for a in B}; assert mul(A,power(A,w-1,p,w),p,w)=={0:1}
        for j,D in enumerate(S):
            # This counter is the exact integer row translation correlation.
            O=Counter((b-d)%w for b in B for d in D)
            for x,v in O.items():
                assert (v%p)-v==(-p if x==0 and i==j and i>0 else 0) and v%p in (0,1)
                exact_carries+=1
            if i==j and i>0:assert O[0]==p+1
            K[i,j]=O;linear_contacts+=len(B)*len(D)
    cuts=0
    if full:
        M=[[K[i,j][(b-a)%w]%p for j in range(n)for b in range(w)] for i in range(n)for a in range(w)]
        assert rank(M,p)==w
        for ell in (2,3,5,7):
            if ell!=p: assert rank(M,ell)==n*w;cuts+=1
    return exact_carries,linear_contacts,cuts
N=[];rows=0;overlaps=0;cuts=0;represented=0
for p,n in product((2,3,5,7,11,17,29),(2,3,6,11)):
    w,S=inventory(p,n);a,b,c=test(p,n,w,S)
    N.append(dict(p=p,n=n,width=w))
    rows+=a;overlaps+=b;cuts+=c;represented+=(n*w)**2
for p,w,S in [(2,8,[(0,),(0,1,3)]),(3,27,[(0,),(0,1,4,6)])]:
    a,b,c=test(p,2,w,S,True);rows+=a;overlaps+=b;cuts+=c;represented+=(2*w)**2
r=dict(status='PASS',inventory_fixtures=N,exact_nonzero_row_carries=rows,ordered_sparse_overlaps=overlaps,represented_all_cross_block_coefficients=represented,explicit_off_prime_full_rank_cuts=cuts)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))

