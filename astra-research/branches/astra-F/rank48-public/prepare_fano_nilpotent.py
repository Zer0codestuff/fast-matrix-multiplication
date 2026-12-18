#!/usr/bin/env python3
from prepare_fano_coverage import *
def main(axis):
    name='4x4x4_48_201'
    R=get(name,axis);L=R['full_rank_fano_planes']
    print(255,len(L));print(*R['rank_each_nonzero_slice'])
    for _,l in L:print(*l)
    for i in range(1,256):print(i,*[sum(((u&i).bit_count()%2)<<j for j,u in enumerate(l)) for _,l in L])
    G=json.loads((D/(name+'_ambient_residual_symmetry.json')).read_text())['ambient_symmetries_and_induced_maps']
    U={j['index'] if 'index' in j else k:j['induced'][axis] for k,j in enumerate(G)}
    K=set(range(1,256));reps=[]
    while K:
        q=min(K);l={mix(g,q) for g in U.values()};assert l<=K;K-=l;reps.append(q)
    print(1);print(0,len(reps),*reps)
    A=json.loads((D/(name+'_residual_nilpotent_pencil_windows.json')).read_text())[axis]
    C=list(map(int,A));assert len(C)==3 and C[0]^C[1]==C[2]
    print(3)
    for i in range(1,256):
        B=[0 if (i&c).bit_count()%2 else 20-sum((i&v).bit_count()%2 for v in A[str(c)]['masks_s_mod_c']) for c in C]
        print(*B,int(all(not (i&c).bit_count()%2 for c in C)))
if __name__=='__main__':main(int(sys.argv[1]))
