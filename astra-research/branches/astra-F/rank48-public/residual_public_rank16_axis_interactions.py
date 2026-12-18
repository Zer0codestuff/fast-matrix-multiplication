#!/usr/bin/env python3
'''Test composition of exact local split tori on the compact rank16 residual.'''
from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
from residual_public_rank16_exact_tangents import chart,D
from residual_public_rank16_local_generators import mat,ma,ms
import json,sys

def main():
    n='4x4x4_48_201';W,C,K=chart(n);J=json.loads((D/(n+'_residual_8cube.json')).read_text());Q=list(map(F,J['residual']))
    X=json.loads((D/'public_rank16_local_generators.json').read_text());P=[[[[F(x) for x in r] for r in G] for G in q['generators']] for q in X]
    H=[[[ (e,[[F(x) for x in r] for r in M]) for e,M in T] for T in y['integer_projectors']] for y in X]
    def torus(Z,k,z):
        Q=[[r[:] for r in q] for q in Z]
        for h in X[k]['changed_terms']:
            for i,A in enumerate(H[k]):
                Q[h][i]=[sum(z**e*sum(x*y for x,y in zip(M[j],Z[h][i])) for e,M in A) for j in range(8)]
        return Q
    def ev(R):return [sum(a[i]*b[j]*c[k] for a,b,c in R) for i,j,k in product(range(8),repeat=3)]
    for i in range(4):assert ev(torus(W,i,F(2)))==Q
    O=[]
    for i,j in combinations(range(4),2):
        G=[ma(mat(A,B),ms(mat(B,A),-1))for A,B in zip(P[i],P[j])];comm=[sum(x!=0 for a in b for x in a) for b in G]
        ok=[]
        for k,l in ((i,j),(j,i)):
            T=torus(torus(W,k,F(2)),l,F(3));V=ev(T);ok.append(sum(q!=x for q,x in zip(Q,V)))
        print('axes',i,j,'nonzero generator commutator entries',comm,'residual errors for generic sequential torus actions',ok,flush=True)
        O.append({'axes':[i,j],'commutator_nonzero':comm,'sequential_residual_errors':ok})
    (D/'public_rank16_axis_interactions.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':main()
