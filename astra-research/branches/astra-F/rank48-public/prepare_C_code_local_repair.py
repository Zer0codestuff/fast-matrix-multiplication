#!/usr/bin/env python3
from prepare_fano_coverage import get,D
from residual_structure import mix
import itertools,json,sys
def main(name,light,tight=False,canonical=False):
    X=get(name,2);rk=X['rank_each_nonzero_slice']
    E=[(i,r,0) for i,r in enumerate(rk,1)]
    for l in (D/'residual_light_idempotent_distance_201.log').read_text().splitlines():
        p,i,r,s=map(int,l.split())
        if p==light:E.append((i,r,1))
    print(light,len(E))
    for e in E:print(*e)
    Q=json.loads((D/(name+'_residual_nilpotent_pencil_windows.json')).read_text())[2]
    for c,u in Q.items():
        w=u['masks_s_mod_c'];a=int(c)
        Z=[x for x in range(1,256) if not (a&x).bit_count()%2 and sum((x&k).bit_count()%2 for k in w)==16]
        assert len(Z)==2
        print(a,*Z)
    if tight:
        from residual_structure import slices,choose_comb
        R=json.loads((D/(name+'_residual_8cube.json')).read_text())['residual']
        S=slices([x%2 for x in R],2)
        for k in range(1,256):print(*choose_comb(S,k))
    M=json.loads((D/(name+'_residual_rank17_binary_verified_flip.json')).read_text())['masks']
    G=json.loads((D/(name+'_ambient_mode_permutation_transports.json')).read_text())['mode_transports']
    S=set()
    for r in G:
        for d in r['preserve_frozen_transports']:
            i=r['mode_permutation'][2];U=d['induced'][2]
            Z=tuple(sorted(mix(U,t[i]) for t in M))
            if sum((x&light).bit_count()%2 for x in Z)==8:S.add(Z)
    if canonical:
        from residual_structure import mat_trans
        from find_rank3_completion import system,solve
        J=json.loads((D/(name+'_ambient_residual_symmetry.json')).read_text())['ambient_symmetries_and_induced_maps']
        St=[]
        for q in J:
            r=q['induced'][2];U=system(r);v=mat_trans([solve(U,1<<i) for i in range(8)])
            if mix(v,light)==light:St.append(r)
        assert len(St) in (4,48)
        S={min(tuple(sorted(mix(a,z) for z in X)) for a in St) for X in S}
    for Z in sorted(S):print(*Z)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),"tight" in sys.argv[3:],"canonical" in sys.argv[3:])
