#!/usr/bin/env python3
'''Find projection policies whose residual pure-outer pencil forces independent kill slots.'''
from residual_release4_five_outer_substitution import prepare,D,span,mul,compatible
from find_rank3_completion import system,solve
from itertools import product
import sys

def main(n='4x4x4_48_201'):
    _,I,_,_,_,G=prepare(n);A=sum(G,[])
    rank2={}
    for ds in ((2,2,2),(1,3,2),(3,1,2)):
        Z={0:0};a,b,c=ds
        def p(u,v,w,a=a,b=b,c=c):return sum(((u>>i&1)&(v>>j&1)&(w>>k&1))<<(i*b*c+j*c+k) for i,j,k in product(range(a),range(b),range(c)))
        Q=[p(u,v,w) for u,v,w in product(range(1,1<<a),range(1,1<<b),range(1,1<<c))];assert len(set(Q))==len(Q)
        for r in range(1,5):
            X={x^q for x,q in product(Z,Q)}-set(Z);Z.update({x:r for x in X})
        rank2[ds]=Z,p
    def quot(V):
        U=list(V)
        for e in (1,2,4):
            if len(system(U+[e]))>len(U):U.append(e)
        assert len(U)==3
        b=system(U);return lambda x:solve(b,x)>>len(V)
    policies={}
    for J in product(range(3),repeat=4):
        W=[[t[m] for m,t in zip(J,A) if m==i] for i in range(3)]
        if any(compatible(w) is None for w in W):continue
        L=[tuple(v for v,k in system([x>>8 for x in w]).values()) for w in W]
        if len(L[2])!=2:continue
        p,q=map(len,L[:2]);ds=3-p,3-q,2
        assert p+q==2 and ds in rank2
        X,Y=map(quot,L[:2]);hist,pq=rank2[ds]
        z=0
        for a,b,c in A:z^=pq(X(a>>8),Y(b>>8),c>>8)
        policies.setdefault((L[0],L[1]),(ds,hist[z],J))
    for P,R in sorted(policies.items()):print(P,R)
if __name__=='__main__':main(*(sys.argv[1:] or []))
