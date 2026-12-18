#!/usr/bin/env python3
"""Exhaust ambient GL(4,2)^3 witnesses preserving the residual; verified local GL(8,2)^3 actions."""
from fractions import Fraction
from pathlib import Path
import itertools,json
from collections import Counter,defaultdict
import sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent))
from lift_core import *
from find_rank3_completion import system,solve
from residual_structure import mat,mat_trans,rank,mix
from residual_f2_equivalence import change
from prepare_fano_coverage import get

def maps4():
    return [A for A in itertools.permutations(range(1,16),4) if rank(A)==4]
def inv(A):
    L=system(A)
    return tuple(solve(L,1<<i) for i in range(len(A)))
def transp(A):
    return tuple(mat_trans(A,len(A)))
def colBasis(m):
    return tuple(mat_trans(mat(m),len(m[0])))
def wordmap(R,P,Q):
    # X is row-major. Right multiplication by Q^-1 projects each row through Q^-T.
    QiT=transp(inv(Q))
    r=[mix(QiT,(R>>(4*i))&15) for i in range(4)]
    out=0
    for i,c in enumerate(P):
        for j in bits(c):out^=r[i]<<(4*j)
    return out
def edges(E0,G,index):
    S={mix(E0,v) for v in range(256)};L=system(E0);assert len(L)==8
    rr={(a,b) for a,b in itertools.product(range(1,16),repeat=2) if sum(b<<(4*j) for j in bits(a)) in S}
    assert len(rr)==6
    f=dict(rr);V=set(f);W=set(f.values());singles=[]
    for b in sorted(W):
        if rank(singles+[b])>len(singles):singles.append(b)
    assert len(singles)==3
    inverse={b:a for a,b in rr}
    look=defaultdict(list)
    for Q in G:look[tuple(mix(Q,b) for b in singles)].append(Q)
    gg={}
    for P in G:
        if {mix(P,a) for a in V}!=V:continue
        targets=tuple(f[mix(P,inverse[b])] for b in singles)
        for Q0 in look[targets]:
            if not all(mix(Q0,b)==f[mix(P,a)] for a,b in rr):continue
            Q=inv(transp(Q0));C=[solve(L,wordmap(X,P,Q)) for X in E0]
            if None in C:continue
            assert rank(C)==8
            gg.setdefault(index[P],{})[index[Q]]=tuple(C)
    return gg,sorted(rr)
if __name__=='__main__':
    G=maps4();I={v:i for i,v in enumerate(G)}
    for nm in sys.argv[1:] or ['4x4x4_48_201','4x4x4_48_canonical']:
        D0=json.loads((D/(nm+'_residual_8cube.json')).read_text());T=[x&1 for x in D0['residual']]
        E=[colBasis(S) for S in D0['ambient_integer_embeddings']]
        F=[edges(e,G,I) for e in E];N=[sum(map(len,M.values())) for M,L in F];print(nm,'modewise ambient pair counts',N,flush=True)
        mats=[]
        A,B,C=[p for p,L in F]
        for j,L in A.items():
            for k,U in L.items():
                for h,V in B.get(k,{}).items():
                    W=C.get(h,{}).get(j)
                    if W is not None:
                        # Verify the triple you would actually use, not merely the spaces.
                        if change(change(change(T,U,0),V,1),W,2)==T:
                            mats.append(((G[j],G[k],G[h]),(U,V,W)))
        print(nm,'residual ambient automorphism triples:',len(mats),flush=True)
        assert mats
        data=[];coverage=[]
        for m in range(3):
            cm=[transp(inv(M[1][m])) for M in mats]
            slices0=set(get(nm,m)['invertible_slices']);orbs=[]
            subset=slices0.copy()
            while subset:
                v=min(subset);O={mix(a,v) for a in cm};assert O<=slices0
                subset-=O;orbs.append(sorted(O))
            F0=[set(q) for q,b in get(nm,m)['full_rank_fano_planes']]
            best=min(sum(bool(set(O)&U) for O in orbs) for U in F0)
            plane=next(sorted(U) for U in F0 if sum(bool(set(O)&U) for O in orbs)==best)
            data.append({'axis':m,'orbit_sizes':list(map(len,orbs)),'orbits':orbs,
                         'plane_touching_fewest_orbits':plane,'rank16_light_slice_cases':best})
            print(nm,m,'invertible slice orbits',list(map(len,orbs)),'best plane',plane,'cases',best,flush=True)
        out={'source':nm,'ambient_mode_pair_counts':N,'ambient_automorphism_count':len(mats),'rank1_pair_graphs_by_mode':[L for M,L in F],'axis_results':data,
             'ambient_symmetries_and_induced_maps':[{'ambient':A,'induced':B} for A,B in mats]}
        (D/(nm+'_ambient_residual_symmetry.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
