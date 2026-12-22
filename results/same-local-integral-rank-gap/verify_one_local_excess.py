"""Standalone exact multiplication, CRT isomorphism, and rank-gap fixtures."""
from collections import defaultdict
from math import gcd, prod, isqrt
import json

def primes(k):
    ans=[]
    x=2
    while len(ans)<k:
        if all(x%j for j in ans if j<=isqrt(x)):ans.append(x)
        x+=1
    return ans

def normalize(D,m=None):
    return {k:v if m is None else v%m for k,v in D.items() if (v if m is None else v%m)}

def add_gate(T,u,v,z):
    for i,x in u.items():
        for j,y in v.items():
            for k,w in z.items():T[i,j,k]+=x*y*w

def stars(ps):
    D={(0,0,0):1}
    adj=defaultdict(int)
    add_gate(adj,{0:1},{0:1},{0:1})
    for i,p in enumerate(ps,1):
        D[0,i,i]=D[i,0,i]=1
        D[i,i,i]=p
        add_gate(adj,{i:1},{0:1,i:p},{i:1})
        add_gate(adj,{0:1},{i:1},{i:1})
    assert D==normalize(adj)
    return D,1+2*len(ps)

def comparison(ps):
    P=prod(ps)
    D,r=stars([P])
    for i in range(2,len(ps)+1):D[i,i,i]=1
    E=defaultdict(int)
    add_gate(E,{0:1},{0:1},{0:1})
    add_gate(E,{0:1},{1:1},{1:1})
    add_gate(E,{1:1},{0:1,1:P},{1:1})
    for i in range(2,len(ps)+1):add_gate(E,{i:1},{i:1},{i:1})
    assert D==normalize(E)
    return D,3+len(ps)-1

def local_iso(ps,j,m):
    P=prod(ps)
    n=len(ps)+1
    # Columns of A -> B. The inverse works over Z/m where every p_i apart
    # from possibly p_j is invertible. j is indexed starting at zero.
    H=[{} for _ in range(n)]
    H[0]={0:1}
    U=[{} for _ in range(n)]
    U[0]={0:1}
    a=P//ps[j]
    H[j+1]={1:pow(a,-1,m)}
    U[1]={j+1:a%m}
    s=2
    for l,p in enumerate(ps,1):
        if l==j+1:continue
        H[0][s]=1
        H[l]={s:p%m}
        v=pow(p,-1,m)
        U[0][l]=-v%m
        U[s][l]=v
        s+=1
    return H,U

def right_product(H,U,m):
    out=[]
    for A in U:
        z=defaultdict(int)
        for i,x in A.items():
            for j,y in H[i].items():z[j]+=x*y
        out.append(normalize(z,m))
    return out

def iso(T,S,H,m=None):
    n=len(H)
    L=defaultdict(int);R=defaultdict(int)
    for (i,j,k),v in T.items():
        for g,w in H[k].items():L[i,j,g]+=v*w
    Ht=[{} for _ in range(n)]
    for i,row in enumerate(H):
        for j,v in row.items():Ht[j][i]=v
    for (i,j,k),v in S.items():
        for u,x in Ht[i].items():
            for w,y in Ht[j].items():R[u,w,k]+=v*x*y
    L,R=normalize(L,m),normalize(R,m)
    assert L==R
    return n**3

def CRT(banks,ms):
    N=prod(ms); n=len(banks[0]); W=[(N//m)*pow(N//m,-1,m) for m in ms]
    ans=[]
    for j in range(n):
        z=defaultdict(int)
        for h,c in zip(banks,W):
            for i,a in h[j].items():z[i]+=c*a
        ans.append(normalize(z,N))
    return ans

def run(n):
    ps=primes(n-1);P=prod(ps)
    A,rA=stars(ps);B,rB=comparison(ps)
    assert (rA,rB)==(2*n-1,n+1)
    # The rational diagonal expansion is integral before inversion, giving
    # an independently verified split-algebra model of both tensors.
    diag={(i,i,i):1 for i in range(n)}
    EA=[{i:1 for i in range(n)}]+[{i:p} for i,p in enumerate(ps,1)]
    EB=[{0:1,1:1},{1:P}]+[{i:1} for i in range(2,n)]
    checks=iso(A,diag,EA)+iso(B,diag,EB)
    primes_here=list(enumerate(ps)) if n<=12 else [(j,ps[j]) for j in (0,1,n//2,n-2)]
    banks=[];invs=[];mods=[]
    for j,p in primes_here+[(0,primes(n)[-1])]:
        for e in (1,3):
            m=p**e
            H,U=local_iso(ps,j,m)
            I=[{i:1} for i in range(n)]
            assert right_product(H,U,m)==right_product(U,H,m)==I
            checks+=iso(A,B,H,m)
        banks.append(H);invs.append(U);mods.append(m)
    M=prod(mods)
    assert gcd(M,P)>1
    H,U=CRT(banks,mods),CRT(invs,mods)
    I=[{i:1} for i in range(n)]
    assert right_product(H,U,M)==right_product(U,H,M)==I
    checks+=iso(A,B,H,M)
    # Independent idempotent inventory through coordinate bits in small dimension.
    if n<=12:
        cntA=cntB=0
        for bit in range(2**n):
            v=[int(bool(bit>>i&1)) for i in range(n)]
            cntA+=all((v[i]-v[0])%p==0 for i,p in enumerate(ps,1))
            cntB+=(v[1]-v[0])%P==0
        assert cntA==2 and cntB==2**(n-1)
    return dict(n=n,A=rA,B=rB,local_max=n+1,brent=2*n**3,
                isomorphism_coefficients=checks,prime_max=ps[-1],composite_modulus=M)

def main():
    R=[run(n) for n in (3,4,7,12,16,32,64,128)]
    print(json.dumps(dict(fixtures=R,brent_coefficients=sum(x['brent'] for x in R),
                          isomorphism_coefficients=sum(x['isomorphism_coefficients'] for x in R)),
                     sort_keys=True,indent=2))

if __name__=='__main__':main()

