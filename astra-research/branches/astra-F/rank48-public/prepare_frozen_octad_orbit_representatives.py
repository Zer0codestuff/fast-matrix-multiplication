#!/usr/bin/env python3
from residual_structure import mix
from prepare_fano_coverage import get,D
import json,itertools,sys
def main(name):
    M=json.loads((D/(name+'_residual_rank17_binary_verified_flip.json')).read_text())['masks']
    B=json.loads((D/(name+'_ambient_mode_permutation_transports.json')).read_text())['mode_transports']
    R=json.loads((D/(name+'_residual_8cube.json')).read_text())['residual']
    print(*[sum((R[64*i+8*j+k]&1)<<(8*i+j) for i in range(8) for j in range(8)) for k in range(8)])
    S=get(name,2)['invertible_slices'];seen=set()
    for b in B:
        P=b['mode_permutation'];T=b['preserve_frozen_transports'][0]['induced']
        A=[[mix(T[a],q[i]) for a,i in enumerate(P)] for q in M]
        for c in S:
            Z=tuple(sorted((a,b) for a,b,w in A if (w&c).bit_count()%2))
            if len(Z)!=8 or (c,Z) in seen:continue
            seen.add((c,Z));U,V=zip(*Z)
            print(c,*U,*V)
    assert len(seen)==204
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
