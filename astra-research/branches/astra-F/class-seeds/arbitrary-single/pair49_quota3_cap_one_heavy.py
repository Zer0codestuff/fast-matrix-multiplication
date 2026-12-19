#!/usr/bin/env python3
"""Cap quotient with four active cosets: necessary native label pairs for one heavy."""
from pair49_quota3_three_active import *
def gen(S,m,V):
    C=[t[m] for t in S]
    ct=Counter();out=[]
    for q,Y,u in V['bucket_entries']:
        k=len(Y);d=u.bit_count()
        # At most |support| sites, and at most 2(2^(k-1)-1) patterns for
        # sites affected by this single heavy group. The other three groups
        # are singleton or contribute exactly one extra pattern/site.
        if min(d,2*((1<<(k-1))-1))<k+3:continue
        ct['heavy_capacity']+=1
        assert k==3 and d==6
        V1=defaultdict(list)
        for i in bits(u):
            x=sum((((Y[r][2]^Y[0][2])>>i)&1)<<(r-1) for r in (1,2))
            assert x;V1[x].append(i)
        if sorted(map(len,V1.values()))!=[2,2,2]:continue
        ct['pattern_pairs']+=1
        w={xor_words(C[i] for i in J) for J in V1.values()}
        if len(w)!=1:continue
        c,=w
        if not c or c not in C:continue
        ct['distinct_labels_match']+=1
        if xor_words(C[J[0]] for J in V1.values()) not in (0,c):continue
        ct['linearity_match']+=1
        out.append({'outside_class':q,'dyads':Y,'support':u,'label':c,
                    'pairs':{h:[(i,C[i]) for i in J] for h,J in V1.items()}})
    print(m,dict(ct),'remaining',len(out),flush=True)
    return {'mode':m,'counts':ct,'remaining':out}
if __name__=='__main__':
    i=int(sys.argv[1]) if len(sys.argv)>1 else 0
    F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();S=[tuple(map(int,l.split())) for l in F[50*i+1:50*(i+1)]]
    Y=json.loads((H/f'pair49_quota3_three_active_{i}.json').read_text())
    X=[gen(S,m,V) for m,V in enumerate(Y)]
    (H/f'pair49_quota3_cap_one_heavy_{i}.json').write_text(json.dumps(X,separators=(',',':'))+chr(10))
