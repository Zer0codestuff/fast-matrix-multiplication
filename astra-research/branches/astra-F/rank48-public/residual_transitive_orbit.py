#!/usr/bin/env python3
"""Rank16 transitive decompositions under the verified 192-group: all possible Sylow-2 orbits."""
from residual_orbit_trace_search import *
from mod8_family_obstruction import kernel
def fixed(H,A,m):
    C=[sum((((A[g][m][j]>>i)&1)^int(i==j))<<(8*k+i) for k,g in enumerate(H) for i in range(8)) for j in range(8)]
    return kernel(C)
def candidate_subgroups_in(S,M,one):
    allg=list(range(len(M)));sub={frozenset({one})};queue=list(sub)
    for H in queue:
        if len(H)==64:continue
        unseen=set(S-H)
        for g in sorted(unseen):
            if g not in unseen:continue
            unseen.difference_update(M[g][h] for h in H)
            R=closure(H,g,M)
            assert R<=S
            if R not in sub:sub.add(R);queue.append(R)
    inv=[M[g].index(one) for g in allg]
    hold=[h for h in sub if len(h)>=16];cover=set();reps=[]
    for H in sorted(hold,key=lambda q:(len(q),sorted(q))):
        if H in cover:continue
        Gj={frozenset(M[g][M[t][inv[g]]] for t in H) for g in allg}
        cover.update(Gj);reps.append(H)
    return sub,reps
def check(H,K,A,M,T):
    seen=set();quotes=[]
    for x in sorted(H):
        if x not in seen:
            quotes.append(x);seen.update(M[x][j] for j in K)
    assert len(quotes)==16 and seen==set(H)
    F=[fixed(sorted(K),A,m) for m in range(3)]
    def apply(x,g,m):return xor_words(A[g][m][i] for i in bits(x))
    cols=[xor_words(rank1(*(apply(v[g],h,g) for g in range(3)),(8,8,8)) for h in quotes) for v in itertools.product(*F)]
    Q=BinaryQuotient.build(cols,512,T)
    out={'H':sorted(H),'K':sorted(K),'coset_representatives':quotes,'fixed_factor_dimensions':list(map(len,F)),'trace_image_rank':len(Q.basis),'target_in_trace_image':not Q.target}
    if Q.target:
        w=Q.lift_dual(1<<next(bits(Q.target)));assert all(not ((a&w).bit_count()%2) for a in cols) and (w&T).bit_count()%2
        out['trace_image_obstruction_dual']=hex(w);return out
    n,m,l=map(len,F);ans=[];ct=0
    if not n*m*l:return out
    for a,b in itertools.product(range(1,1<<n),range(1,1<<m)):
        V=[xor_words(cols[(m*i+j)*l+k] for i in bits(a) for j in bits(b)) for k in range(l)]
        x=solve(system(V),T);ct+=1
        if x is None:continue
        r=[xor_words(G[j] for j in bits(v)) for G,v in zip(F,[a,b,x])]
        ans=[tuple(apply(r[j],h,j) for j in range(3)) for h in quotes]
        assert len(set(ans))==16 and xor_words(rank1(*v,(8,8,8)) for v in ans)==T
        break
    out.update({'factor_pairs_exhausted_until_match':ct,'rank16_orbit_found':bool(ans)})
    if ans:out['residual_rank16_binary_factors']=ans
    return out
if __name__=='__main__':
    nm=sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201'
    D0=json.loads((D/(nm+'_residual_8cube.json')).read_text());T=sum((v&1)<<i for i,v in enumerate(D0['residual']))
    A=[tuple(map(tuple,g['induced'])) for g in json.loads((D/(nm+'_ambient_residual_symmetry.json')).read_text())['ambient_symmetries_and_induced_maps']]
    assert len(A)==len(set(A))==192
    I={v:i for i,v in enumerate(A)};one=I[tuple(tuple(1<<j for j in range(8)) for _ in range(3))]
    M=[[I[compose(a,b)] for b in A] for a in A]
    sylow,_,_=candidate_subgroups(M,one)
    S,reps=candidate_subgroups_in(sylow,M,one)
    inv=[M[x].index(one) for x in range(len(M))]
    results=[]
    for H in reps:
        h=len(H);seen=set()
        for K in sorted(S,key=lambda k:(len(k),sorted(k))):
            if len(K)!=h//16 or not K<=H or K in seen:continue
            seen.update(frozenset(M[g][M[k][inv[g]]] for k in K) for g in H)
            out=check(H,K,A,M,T);results.append(out)
            if out.get('rank16_orbit_found'):
                print('EXACT RANK16',out,flush=True)
                (D/(nm+'_exact_transitive_rank16_binary.json')).write_text(json.dumps(out,indent=2)+'\n')
    print(Counter((len(r['H']),r['target_in_trace_image'],r.get('rank16_orbit_found')) for r in results))
    out={'source':nm,'subgroup_count_within_chosen_sylow2':Counter(map(len,S)),
        'large_group_conjugacy_representatives':Counter(map(len,reps)), 'all_cases':results}
    (D/(nm+'_transitive_ambient_orbit_rank16.json')).write_text(json.dumps(out,indent=2)+'\n')
