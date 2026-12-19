#!/usr/bin/env python3
"""Finite outer-face atlas for any inner isotopes of nested Strassen over F2."""
from strassen_nested_seed49 import *

def rref(d,k):
    for K in combinations(range(d),k):
      O=set(K)
      S=[[j for j in range(p) if j not in O] for p in K]
      for q in product(*(range(1<<len(x)) for x in S)):
        yield tuple((1<<p)|sum(1<<j for i,j in enumerate(U) if u>>i&1) for p,U,u in zip(K,S,q))

def indep(L):
    return any(a&15 for a in L) and any(a>>4 for a in L) and any((a&15)!=(a>>4) for a in L)

def run(m):
    a,b=(m+1)%3,(m+2)%3
    Z=[(bitcode(t[a]),bitcode(t[b])) for t in F0];mat=lambda x,y:sum(y<<(4*k) for k in bits(x))
    B={xor_words(mat(*Z[j]) for j in bits(u)):u for u in range(128)};assert len(B)==128
    D=[];G=[]
    for u in range(256):
        H=[B.get(mat(u&15,v&15)^mat(u>>4,v>>4),-1) for v in range(256)];D.append(H)
        G.append(sum(1<<i for i,x in enumerate(H) if x>=0))
    H0=Counter();H1=Counter();J=Counter();E={};W=Counter()
    for k in range(1,5):
      for L in rref(8,k):
        H0[k]+=1
        if not indep(L):continue
        q=(1<<256)-1
        for x in L:q&=G[x]
        if q.bit_count()<2:continue
        Q=list(system_cols(bits(q)).values());h=len(Q)
        if not indep(Q):continue
        assert 1<<h==q.bit_count()
        H1[k,h]+=1
        F=list(system_cols(D[u][v] for u,v in product(L,Q)).values());U=0
        for h0 in F:U|=h0
        j=U.bit_count();J[k,h,j,len(F)]+=1
        W[U]+=1
        if U not in E:E[U]=[L,Q,F]
    assert tuple(H0.values())==(255,10795,97155,200787)
    print(m,Z,dict(H1),'k,h,support,dense',(sorted(J.items())),flush=True)
    print('supports',sorted(W.items()),flush=True)
    return {'mode':m,'outer_terms':Z,'subspaces':dict(H0),'admissible_dimensions':list(H1.items()),'rank2_support_histogram':list(J.items()),'outer_supports':list(W.items()),'examples':E}
if __name__=='__main__':
    A=[run(m) for m in range(3)]
    (H/'strassen_nested_rank2_outer.json').write_text(json.dumps(A,separators=(',',':'))+chr(10))
