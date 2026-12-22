#!/usr/bin/env python3
from collections import defaultdict
from itertools import product
from random import Random
from fmm_C935_subfield_rectangle_replay import m_mul,m_add

def check(k):
    U={(i,0):1 for i in range(k)}; UP={(i,1):1 for i in range(k)}
    V=U.copy();VP=UP.copy()
    order=list(range(k))
    Random(337+k).shuffle(order)
    def f(U,delta):
        out=U.copy()
        for loc,val in delta.items():out[loc]=out.get(loc,0)+val
        return {k:v for k,v in out.items() if v}
    def gate(C,A,B,weight=1):
        for (u,l),a in A.items():
            for (v,t),b in B.items():C[u,l,v,t]+=weight*a*b
    def restricted(f,i,L,sign):
        ff={key:val for key,val in f.items() if key[0]!=i}
        ff[i,L]=sign
        return ff
    counts=[0,0,0]
    for at in range(0,k-1,2):
        i,j=order[at:at+2]
        x=f(U,{(i,0):-1,(i,1):1})
        y=f(VP,{(j,0):1,(j,1):-1})
        for is_left,z in ((True,i),(False,j)):
            result=defaultdict(int)
            if is_left:
                gate(result,U,V)
                a=U; b=f(y,V)
            else:
                gate(result,UP,VP)
                a=f(x,UP);b=VP
            gate(result,x,y)
            gate(result,restricted(a,z,2,1),restricted(b,z,2,-1),-1)
            for u,l,v,t in product(range(k),range(3),range(k),range(3)):
                r=result[u,l,v,t]
                if u==v==z:assert r==int(l==t)
                elif u!=z and v!=z:assert r==0
                counts[0]+=1
                if r and (u!=v):counts[1]+=1
            rng=Random(235+k+z)
            sample=lambda:tuple(rng.randrange(-4,5) for _ in range(4))
            X={(u,l):sample() for u,l in product(range(k),range(3))}
            Y={(v,t):sample() for v,t in product(range(k),range(3))}
            g=(0,0,0,0); exp=(0,0,0,0)
            for (u,l,v,t),r in result.items():
                if u!=v:continue
                g=m_add(g,tuple(r*x for x in m_mul(X[u,l],Y[v,t])))
            for l in range(3):exp=m_add(exp,m_mul(X[z,l],Y[z,l]))
            assert g==exp
            counts[2]+=1
    print(k,"coeff",counts[0],"anchored nonzero",counts[1],"ordered outputs",counts[2])
for k in (3,4,8,11,16,27):check(k)
print("ALL PASS")

