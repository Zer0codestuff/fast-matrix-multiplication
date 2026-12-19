#!/usr/bin/env python3
"""Exact mod4 Jacobian via quotient by all third-mode derivatives; optimized repeated cosets."""
from split_incident_flip import *
from random import Random
STRETCH=tuple(sum(((x>>j)&1)<<(16*j) for j in range(8)) for x in range(256))
def stretch(u):
    v=0;s=0
    while u:v|=STRETCH[u&255]<<s;u>>=8;s+=128
    return v
def dyad(a,b):return sum(b<<(16*i) for i in bits(a))

class Fast:
    def __init__(self,old):
        self.base=[dyad(a,b) for a,b,c in old];self.W=BinaryQuotient.build(self.base,256,0);self.cache={}
    def test(self,T):
        X=[dyad(a,b) for a,b,c in T]
        add=sorted(set(self.W.project(x) for x in X)-{0})
        if len(add)>1 or len(system_cols(X))!=47+len(add):return member(system_cols(jacobian(T,shape)),residual(T,shape,goal))
        key=add[0] if add else 0
        if key not in self.cache:
            Y=list(self.base)
            if key:Y.append(next(x for x in X if self.W.project(x)==key))
            Q=BinaryQuotient.build(Y,256,0)
            rows=tuple(stretch(x) for x in Q.q)
            self.cache[key]=[rows,{},{}]
        rows,A,B=self.cache[key]
        def a_cols(a):
            if a not in A:
                A[a]=[xor_words(rows[16*j+i] for j in bits(a)) for i in range(16)]
            return A[a]
        def b_cols(b):
            if b not in B:
                B[b]=[xor_words(rows[16*i+j] for j in bits(b)) for i in range(16)]
            return B[b]
        r=residual(T,shape,goal)
        rr=xor_words(rows[j]*((r>>(16*j))&65535) for j in range(256) if ((r>>(16*j))&65535))
        cols=(u*c for a,b,c in T for u in b_cols(b)+a_cols(a))
        return member(system_cols(cols),rr)
if __name__=='__main__':
    P=H/'nonspecial_pairspan_superspaces.json';U=json.loads(P.read_text())
    t=time.monotonic();tests=0;rand=Random(49)
    for W in U[:4]:
        n,m=W['name'],W['mode'];old=read(n);old=[tuple(x[j] for j in ((m+1)%3,(m+2)%3,m)) for x in old]
        H0=Fast(old)
        for T in rand.sample(W['candidates'],20):
            assert H0.test(T)==member(system_cols(jacobian(T,shape)),residual(T,shape,goal))
            tests+=1
    print('independent agreement',tests,'seconds',round(time.monotonic()-t,2),flush=True)
