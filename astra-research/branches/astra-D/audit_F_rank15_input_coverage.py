"""Recompute the two light cases and all 324 dimension-thirteen octads from the raw residual."""
from collections import Counter,defaultdict
from itertools import product,combinations
from pathlib import Path
import json
import numpy as np
from audit_F_rank15_offblock_independent import F,N,read,bit,linear,basis,red,span,trans,prod,inv,pack

def main():
    R=read('_residual_8cube')['residual']
    Z=np.array(R,dtype=np.int64).reshape(8,8,8)%2
    S=[[sum((R[(i*8+j)*8+k]&1)<<j for j in range(8)) for i in range(8)]for k in range(8)]
    def slice(q):return [linear(q,[M[i] for M in S]) for i in range(8)]
    assert len(basis(map(lambda t:pack(t,8),S)))==8
    plane=span((4,49,83));assert len(plane)==8
    assert all(len(basis(slice(q)))==8 for q in plane if q)
    W=read('_ambient_residual_symmetry')['ambient_symmetries_and_induced_maps']
    def array(col):return np.array([[(v>>i)&1 for v in col] for i in range(8)],dtype=np.int64)
    def transform(A):return np.einsum('ai,bj,ck,ijk->abc',*map(array,A),Z,optimize=True)%2
    for z in W:
        assert all(len(basis(A))==8 for A in z['induced'])
        assert np.array_equal(transform(z['induced']),Z)
    orbit={i:{linear(i,trans(z['induced'][2],8)) for z in W} for i in (4,7)}
    assert len(orbit[4])==4 and len(orbit[7])==48
    assert plane-{0}<=orbit[4]|orbit[7]
    T=json.load(open(F/'201_to_canonical_ambient_binary_transports.json'))['transports'][0]['induced']
    Z1=np.array(json.load(open(F/'4x4x4_48_canonical_residual_8cube.json'))['residual'],dtype=np.int64).reshape(8,8,8)%2
    assert all(len(basis(A))==8 for A in T) and np.array_equal(transform(T),Z1)
    rows=defaultdict(list)
    for l,q,d,M in (tuple(map(int,t.split())) for t in (F/'residual_light_idempotent_distance_201.in').read_text().splitlines()):
        rows[l].append(q)
        assert pack(prod(slice(q),inv(slice(l))),8)==M
    for l,U in rows.items():
        assert sorted(U)==[q for q in range(1,256) if q!=l and q<q^l]
    O={};Ds=set()
    for l in (4,7):
        Mi=inv(slice(l));T={q:prod(slice(q),Mi) for q in range(256)}
        ide={q for q,M in T.items() if prod(M,M)==M}
        Q3={tuple(sorted(span((l,a,b)))) for a,b in combinations(sorted(ide),2) if len(span((l,a,b)))==8 and span((l,a,b))<=ide}
        Q4={tuple(sorted(span((*x,a)))) for x in Q3 for a in ide if a not in x and span((*x,a))<=ide}
        assert not Q4
        O[l]=dict(number_idempotent_masks=len(ide),dimension3_spaces=len(Q3),dimension4_spaces=len(Q4))
        for U in Q3:
            P=defaultdict(list)
            for x in range(1,256):
                t=tuple(linear(x,trans(T[q],8)) for q in U)
                if all(y in (0,x) for y in t):P[tuple(bool(y) for y in t)].append(x)
            assert sorted(map(len,P.values()))==[3,3,3,3]
            for A0 in product(*(list(combinations(v,2)) for v in P.values())):
                A=sorted(i for t in A0 for i in t)
                B=inv(trans(A,8))
                D=tuple(sorted(pack([b if a>>j&1 else 0 for j in range(8)],8) for a,b in zip(A,B)))
                assert len(basis(D))==8
                Ds.add(D)
    assert len(Ds)==324
    I=[]
    for line in (F/'residual_frozen_octad_global_dim13_201.in').read_text().splitlines():
        p=list(map(int,line.split()))
        if len(p)==8:
            assert p==[pack(M,8) for M in S];continue
        l,*X=p;assert l==4
        A,B=X[:8],X[8:]
        J=inv(slice(l))
        V=tuple(sorted(pack([linear(b,J) if a>>k&1 else 0 for k in range(8)],8) for a,b in zip(A,B)))
        assert V in Ds;I.append(V)
    assert len(I)==324 and set(I)==Ds
    D=dict(full_rank_fano_plane=sorted(plane-{0}),orbit_sizes={k:len(v) for k,v in orbit.items()},all_192_symmetries_checked=True,canonical_transport_exists=True,pencils_input_counts={k:len(v) for k,v in rows.items()},maximal_idempotent_subspace_counts=O,independent_octad_count=len(Ds),input_octads_exact_match=True)
    Path('audit_F_rank15_input_coverage_result.json').write_text(json.dumps(D,indent=2)+'\n')
    print(D,flush=True)
if __name__=='__main__':main()
