#!/usr/bin/env python3
"""Find small integer relations in an exact high-precision 2-adic lift using LLL."""
from residual_binary_rank_lift import *
from math import gcd
from collections import Counter
def roundF(x):return (2*x.numerator+x.denominator)//(2*x.denominator)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def gs(B):
    P=[];N=[];Mu=[]
    for b in B:
        p=list(map(F,b));M=[]
        for a,k in zip(P,N):
            r=dot(b,a)/k;M.append(r)
            p=[x-r*y for x,y in zip(p,a)]
        Mu.append(M);P.append(p);N.append(dot(p,p))
    return P,N,Mu
def lll(B):
    B=[list(map(int,b)) for b in B]
    _,N,M=gs(B);k=1
    while k<len(B):
        for j in range(k-1,-1,-1):
            t=roundF(M[k][j])
            if t:
                B[k]=[x-t*y for x,y in zip(B[k],B[j])]
                M[k][j]-=t
                for l in range(j):M[k][l]-=t*M[j][l]
        if N[k] >= (F(3,4)-M[k][k-1]**2)*N[k-1]:
            k+=1
        else:
            B[k-1],B[k]=B[k],B[k-1]
            _,N,M=gs(B);k=max(k-1,1)
    return B
def relations(values,mod):
    r=len(values)
    L=[[mod]+[0]*r]
    for i,x in enumerate(values):
        L.append([-x%mod]+[int(i==j) for j in range(r)])
    Z=lll(L)
    assert all((k[0]+dot(k[1:],values))%mod==0 for k in Z)
    S=[]
    for r in Z:
        g=gcd(*r);v=[x//g for x in r]
        if (v[0]+dot(v[1:],values))%mod==0:
            s=next((x for x in reversed(v) if x),0)
            if s<0:v=[-x for x in v]
            S.append(v)
    return sorted(S,key=lambda r: (max(abs(x) for x in r), sum(x*x for x in r)))
def minrel(a,m,deg=8,maxcoeff=10**14):
    for d in range(1,deg+1):
        for r in relations([pow(a,j,m) for j in range(1,d+1)],m):
            if r[-1] and max(map(abs,r))<=maxcoeff:
                return r
def show(path,n=8):
    R=json.loads(path.read_text());M=R['terminal_test_modulus']
    T=[x for t in R['terminal_centered_factors'] for f in t for x in f]
    vals=Counter(T);print('bits',M.bit_length()-1,'distinct values',len(vals),flush=True)
    F=[]
    for i,x in enumerate(T):
        if x in (0,1,-1):continue
        X=minrel(x,M,n)
        if X:print(i,'degree',len(X)-1,'relation',X,flush=True);F.append([i,X])
        if i>=160 and len(F)>40:break
    path.with_name(path.stem+'_algebraic_relations.json').write_text(json.dumps({'relations':F},separators=(',',':'))+'\n')
if __name__=='__main__':show(Path(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 8)
