#!/usr/bin/env python3
'''Exact seeded 22-term schemes and compressed 11³ pencil for the (3,3,3) release-five fibre.'''
from residual_release4_rank20_pencil_sat import D
from residual_structure import rank,xor_words
from find_rank3_completion import system,solve
from itertools import product
import sys,json

def main(n='4x4x4_48_201'):
    R=json.loads((D/(n+'_residual_8cube.json')).read_text());I=[0,1,2,20,28]
    F={i:t for i,t in zip(R['frozen_ids'],R['frozen_tensor_factorization'])}
    X=json.loads((D/(n+'_residual_rank17_integer_population_verified.json')).read_text())['cells_with_small_Z_points']
    mask=lambda v:sum((int(x)&1)<<i for i,x in enumerate(v))
    E=R['ambient_integer_embeddings']
    B=[[mask([u[j] for u in U]) for j in range(8)] for U in E]
    A=[[mask(v) for v in F[i]] for i in I]
    for t in A:
        for k,v in enumerate(t):
            if rank(B[k]+[v])>len(B[k]):B[k].append(v)
    assert tuple(map(len,B))==(11,11,11)
    L=[system(a) for a in B]
    G=[tuple(solve(S,w) for S,w in zip(L,v)) for v in A]
    def to_ambient(f,B0):return mask([sum(x*y for x,y in zip(row,f)) for row in B0])
    def evaluate(T):return [sum(sum((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in T)%2<<(11*i+j) for i,j in product(range(11),repeat=2)) for k in range(11)]
    P=[];seen=set()
    for k,data in enumerate(X):
        V=data[4]
        Z=[tuple(solve(S,to_ambient(f,M)) for S,f,M in zip(L,v,E)) for v in V]+G
        O=tuple(sorted(Z))
        if O not in seen:seen.add(O);P.append(Z)
    T=evaluate(P[0]);assert all(evaluate(U)==T for U in P)
    (D/'residual_release5_hard_population_201.in').write_text(''.join(f'{len(L)}\n'+''.join(' '.join(map(str,z))+'\n' for z in L) for L in P))
    (D/'residual_release5_hard_pencil_201.in').write_text('11 11 11\n'+' '.join(map(str,T))+'\n')
    (D/(n+'_release5_hard_embedding.json')).write_text(json.dumps({'released':I,'basis':B,'profile':[11,11,11],'slices':T,'outer_factors':G,'seed_count':len(P)},separators=(',',':'))+'\n')
    print('verified',len(P),'22-product seeds, dims 11×11×11')
if __name__=='__main__':main(*(sys.argv[1:] or []))
