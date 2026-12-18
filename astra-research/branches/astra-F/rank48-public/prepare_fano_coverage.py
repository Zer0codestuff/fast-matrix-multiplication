#!/usr/bin/env python3
"""Check all 255 slices and all-invertible binary 3-dimensional subspaces."""
from pathlib import Path
import itertools,json,sys
from collections import Counter
from residual_structure import *
D=Path(__file__).resolve().parent
def get(n,m):
    T=json.loads((D/(n+'_residual_8cube.json')).read_text())['residual']
    S=slices(T,m);rk={x:rank(choose_comb(S,x)) for x in range(1,256)}
    full={x for x,v in rk.items() if v==8};F={}
    for a,b,c in itertools.combinations(sorted(full),3):
        q=(a,b,c,a^b,a^c,b^c,a^b^c)
        if all(v in full for v in q):F.setdefault(tuple(sorted(q)),(a,b,c))
    assert len(full)==72 and len(F)==16
    PAT={}
    for v in range(1,256):
        x=[sum(((a&v).bit_count()%2)<<j for j,a in enumerate(l)) for l in F.values()]
        if all(x):PAT[v]=x
    assert len(PAT)==89
    return {'scheme':n,'axis':m,'rank_each_nonzero_slice':[rk[x] for x in range(1,256)],'invertible_slices':sorted(full),'full_rank_fano_planes':[(S,b) for S,b in F.items()],'factor_directions_not_annihilating_any_plane':PAT}
if __name__=='__main__':
    A=[get(n,m) for n in ('4x4x4_48_201','4x4x4_48_canonical') for m in range(3)]
    (D/'residual_8cube_allFano_planes.json').write_text(json.dumps(A,indent=2)+'\n')
    if len(sys.argv)>1:
        v=A[int(sys.argv[1])];p=v['factor_directions_not_annihilating_any_plane']
        if '--full' in sys.argv:
            p={i:[sum(((a&i).bit_count()%2)<<j for j,a in enumerate(l)) for _,l in v['full_rank_fano_planes']] for i in range(1,256)}
        print(len(p),16)
        print(*v['rank_each_nonzero_slice'])
        if '--full' in sys.argv:
            for _,b in v['full_rank_fano_planes']:print(*b)
        for d,row in p.items():print(d,*row)
        if '--orbits' in sys.argv:
            assert '--full' in sys.argv
            A0=json.loads((D/(v['scheme']+'_ambient_residual_symmetry.json')).read_text())
            G=[g['induced'][v['axis']] for g in A0['ambient_symmetries_and_induced_maps']]
            def orbits(G,cut):
                unseen=set(range(cut,256));Q=[]
                while unseen:
                    u=min(unseen);orb={mix(g,u) for g in G};assert orb<=unseen
                    unseen-=orb;Q.append(sorted(orb))
                return Q
            zreps=sorted((q[0] for q in orbits(G,0)),key=lambda x:(x==0,x))
            print(len(zreps))
            for z in zreps:
                G0=[g for g in G if mix(g,z)==z]
                reps=[q[0] for q in orbits(G0,1)]
                print(z,len(reps),*reps)
    else:
        for v in A: print(v['scheme'],v['axis'],len(v['full_rank_fano_planes']),len(v['factor_directions_not_annihilating_any_plane']))
