#!/usr/bin/env python3
"""Independent explicit physical-permutation averaging to test conditional output indices."""
from itertools import product, permutations
from fractions import Fraction as Q
from pathlib import Path
import json
from verify_D825_DPS48_random_signed_orientation_variance import term_summaries,entry_averages,outer_average
n=4
ps=list(permutations(range(4)))
def sym(s):
 v=[[(i*(j+s)+3*i*i+s*(j+1))%11-5 for j in range(3)]for i in range(16)]
 return [[sum(a*b for a,b in zip(u,w))for w in v]for u in v]
A=[sym(2),sym(5),sym(7)];B=[sym(3),sym(4),sym(9)]
weights=[[(x*(i+3)+i*i+3*x)%7+1 for i in range(len(A))]for x in range(16)]
V=[term_summaries(a,b) for a,b in zip(A,B)]
E=entry_averages(V,weights)
W=outer_average(V,weights[7])
out=[]
for k,(e,f) in enumerate(product(range(2),repeat=2)):
    i=0 if e else 1;l=0 if f else 1
    for z,((j,h),(J,H)) in enumerate([((0,0),(0,0)),((0,0),(1,1)),((0,1),(0,1)),((0,1),(1,0))]):
        exact=0;absolute=0
        for R,S,T in product(ps,repeat=3):
            p,q=R[0],T[0];r,t=R[i],T[l]
            a,b,c,d=4*r+S[j],4*r+S[J],4*S[h]+t,4*S[H]+t
            exact+=sum(w*K[a][b]*L[c][d]for w,K,L in zip(weights[4*p+q],A,B))
            absolute+=sum(w*K[a][b]*L[c][d]for w,K,L in zip(weights[7],A,B))
        ii=min(z,2) if z<3 else 1
        assert Q(exact,len(ps)**3)==E[k][ii]
        assert Q(absolute,len(ps)**3)==W[ii]
        out.append([e,f,z,str(Q(exact,len(ps)**3))])
# Verify the sign character logic independently on an absolute set of coordinates.
for i,I,j,p,J,P,k,K in product(range(2),repeat=8):
    if i!=I or k!=K or not ((j==p and J==P)or sorted((j,p))==sorted((J,P))):
       x=sum(rs[i]*rs[I]*cs[k]*cs[K]*ss[j]*ss[p]*ss[J]*ss[P]
             for rs,ss,cs in product(product((-1,1),repeat=2),repeat=3))
       assert x==0
o=dict(permutations_per_entry=len(ps)**3,entry_and_Frobenius_scalar_equalities=32,
       matched_varied_weights_and_psd_fixture=True,example_checks=out)
Path('verify-D825-twirl-indexing-direct-permutations.json').write_text(json.dumps(o,indent=2)+'\n')
print(json.dumps({k:v for k,v in o.items()if k!='example_checks'}))
