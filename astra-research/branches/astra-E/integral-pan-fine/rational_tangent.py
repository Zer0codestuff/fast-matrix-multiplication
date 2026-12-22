#!/usr/bin/env python3
from fractions import Fraction
from itertools import product
import json
from coupled_tangent import source,jac

def rank(cols):
    piv={}
    for col in cols:
        col={i:Fraction(v) for i,v in col.items() if v}
        while col:
            p=min(col);s=col[p]
            if p not in piv:
                piv[p]={i:v/s for i,v in col.items()}
                break
            for i,v in piv[p].items():
                w=col.get(i,0)-s*v
                if w:col[i]=w
                else:col.pop(i,None)
    return len(piv)

T,d=source(1)
for b,c in [(0,1),(0,2),(1,2)]:
    k=rank({i*d+j:x*y for i,x in f[b].items() for j,y in f[c].items()} for f in T)
    assert k==7
    print(json.dumps(dict(pair=[b,c],rank_Q=k)))

# Cyclic physical gauge (Z_s F_s-F_s Z_{s+1}), then balance
# the first two factors in each term using the third factor.
def deriv(z,i,j):
    col={}
    for q,F in enumerate(T):
        G=[{} for _ in range(3)]
        for a,h in enumerate(F):
            if a==z:
                for k in range(2):
                    G[a][2*i+k]=h.get(2*j+k,0)
            if (a+1)%3==z:
                for k in range(2):
                    G[a][2*k+j]=G[a].get(2*k+j,0)-h.get(2*k+i,0)
        for a in range(2):
            p=min(F[a]);u=Fraction(G[a].get(p,0),F[a][p])
            for k,v in F[a].items():G[a][k]=G[a].get(k,0)-u*v
            for k,v in F[2].items():G[2][k]=G[2].get(k,0)+u*v
        col.update({(3*q+a)*d+k:w for a,g in enumerate(G) for k,w in g.items() if w})
    return col
assert rank(deriv(z,i,j) for z,i,j in product(range(3),range(2),range(2)))==9
print('{"fine_physical_gauge_dimension_Q":9}')
for n,expect in [(1,61),(3,398),(4,902)]:
    t,d=source(n);k=rank(jac(t,d));N=len(t)*(3*d-2)
    assert k==expect
    print(json.dumps(dict(n=n,m=d//4,rank_Q=k,nullity_Q=N-k,gauge_fixed_variables=N)))
