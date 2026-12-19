"""Cross the certified rare A255 boundary and materialize independently exact binary seeds."""
from binary312_small_rank_packets_complete6_replay import *
from binary312_A255_exact_flip_component_orbits import neighbors,fields
from itertools import chain
def work():
    A=load_all()[0];assert exact(A)==target
    Q=json.loads(Path('binary312_A255_exact_flip_factorized_orbit_result_all_states.json').read_bytes())
    G=json.loads(Path('binary312_A255_sixteen_component_orbit_coordinates.json').read_bytes())
    J=G['slots'];L=[150,152,157,262];v=4363688853504
    z=Path('binary312_A255_sixteen_component_focus_witness.txt').read_text().splitlines()
    X=expand([tuple(map(int,l.split()))for l in z[1:]],G['basis'])
    assert exact(X)==exact([A[i]for i in J])
    O=next(z['states']for z in Q if z['part']==L)
    good=[]
    for S in O:
        S=[tuple(t)for t in S]
        if not any(t[0]==v for t in S):continue
        P=X+S
        for I,T,move in neighbors(P):
            if all(j<16 for j in I) or all(j>=16 for j in I):continue
            R=[t for j,t in enumerate(P)if j not in I]+list(T)
            assert exact(R)==exact(P)
            N=list(A)
            for i,t in zip(J+L,R):N[i]=t
            N=sorted(reduce(N));assert exact(N)==target
            good.append((move,N))
    # Verify an additive exact lower bound on both communicating blocks.
    Z=[42,54,66,68]
    def fr(S,h):return len(Linear(A[j][h]for j in S).p)
    assert [fr(J+L+Z,h)for h in (1,2)]==[fr(J,h)+fr(L,h)+fr(Z,h)for h in (1,2)]
    assert fr(L,1)==fr(Z,1)==4
    out=[]
    for k,(move,N) in enumerate(good):
        f=Path(f'binary312_A255_forced_nonlinear_seed_{k:02d}.in')
        f.write_text(str(len(N))+'\n'+'\n'.join(' '.join(map(str,t))for t in N)+'\n')
        out.append(dict(path=f.name,move=move,active=len(N)))
    print('verified crossing states',len(out), 'rank24 by direct V/W block separators',flush=True)
    Path('binary312_A255_sixteen_component_force_contact_result.json').write_text(json.dumps(dict(cross=out,components=[J,L,Z],paired_disjoint_axes=[1,2],additive_ranks=[16,4,4]),indent=2))
if __name__=='__main__':work()
