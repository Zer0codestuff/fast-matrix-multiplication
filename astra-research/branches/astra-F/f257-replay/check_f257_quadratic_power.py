#!/usr/bin/env python3
from itertools import product
import json
def om(a,b,k):
    x,y=a;z,w=b
    return (x*z+y*w)%k,(x*w+y*z+y*w)%k
def add(a,b,k):return tuple((a[i]+b[i])%k for i in range(len(a)))
def multsplit(A,B,k):return sum((om(A[i:i+2],B[i:i+2],k) for i in range(0,len(A),2)),())
def tr(A):return list(map(list,zip(*A)))
def rank2(A):
    B=[sum((x&1)<<j for j,x in enumerate(a)) for a in A]
    piv={}
    for v in B:
        while v:
            m=v.bit_length()-1
            if m not in piv:piv[m]=v;break
            v^=piv[m]
    return len(piv)
def mul_tensor_basis(a,b,k):
    states=[((),1)]
    for x,y in zip(a,b):
        if x*y==1:states=[(s+(t,),c) for s,c in states for t in (0,1)]
        else:states=[(s+(x+y,),c) for s,c in states]
    return states
def one(h,k):
    bits=list(product((0,1),repeat=h));opts=list(product((0,1),repeat=h-1))
    vecs={}
    for a in bits:
        out=()
        for sig in opts:
            v=(1,0)
            for i,b in enumerate(a):
                if not b:continue
                t=(0,1) if i==0 or sig[i-1]==0 else (1,-1)
                v=om(v,t,k)
            out+=v
        vecs[a]=out
    assert rank2(tr(list(vecs.values())))==2**h
    tests=0
    for a,b in product(bits,repeat=2):
        v=(0,)*2**h
        for c,sg in mul_tensor_basis(a,b,k):
            assert sg==1
            v=add(v,vecs[c],k)
        assert v==multsplit(vecs[a],vecs[b],k)
        tests+=1
    return dict(power=h,modulus=k,dimension=2**h,exact_crt_basis_multiplications=tests,expected_products_over_local=3*2**(h-1))
# Match the literal original two probe matrices to the two coefficient outputs.
I=[[1,0],[0,1]];T=[[0,1],[1,1]];Ti=[[-1,1],[1,0]]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mtl(A,x):return [dot(a,x) for a in A]
for x,b in product(I,repeat=2):
    a=mtl(Ti,x)
    raw=(a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0]+a[1]*b[1])
    assert (raw[1],raw[0]+raw[1])==(dot(x,b),dot(x,mtl(T,b)))
print(json.dumps(dict(status='PASS',seed_probe_coefficients=8,fixtures=[one(h,2**j) for h in range(1,5) for j in (1,2,7)]),indent=2))
