#!/usr/bin/env python3
"""Hamming-code rank patterns for seven active thin cosets."""
from pair49_shrink import *

def gen(S,F,m):
    C=[t[m] for t in S];A,B=[[t[(m+j)%3] for t in S] for j in (1,2)]
    inp=' '.join(map(str,A+B))+chr(10)
    Z=subprocess.run([str(H/'pair49_rank4.run'),'30000000','49'],input=inp,encoding='utf-8',capture_output=True,check=True)
    hh,ss,*L=Z.stdout.splitlines();assert int(ss.split()[2])<30000000
    masks=[list(map(int,l.split())) for l in L]
    ct=Counter();out=[]
    for U,CC in F['4']['extremal']:
        assert len(CC)==8
        I=[C.index(z) for z in CC]
        M=sum(1<<j for j in I);P=system_cols(CC);assert len(P)==4
        basis=list(P.values());phys={xor_words(basis[k] for k in bits(v)):v for v in range(16)}
        S0=[sum(1<<i for i in I if (phys[C[i]]&u).bit_count()%2) for u in range(16)]
        P3={u&M for u,rk in masks if rk<=3}
        P4={u&M for u,rk in masks if rk<=4}
        q3={u for u in range(16) if S0[u] in P3};q4={u for u in range(16) if S0[u] in P4}
        d=Counter()
        for h in range(1,16):
            H0={x for x in range(16) if (x&h).bit_count()%2==0}
            if not H0<=q4:continue
            for v in range(1,16):
                if v in H0:continue
                if any(v^w not in q3 for w in H0-{0}):continue
                d['hamming_candidates']+=1
                out.append({'native_common_labels':CC,'indices':I,'hyperplane':sorted(H0),'weight7':v,
                            'admissible_rank3_labels':sorted(q3),'admissible_rank4_labels':sorted(q4)})
        print(m,I,sorted(q3),sorted(q4),dict(d),flush=True)
        ct.update(d)
    return {'mode':m,'counts':ct,'remaining':out}
if __name__=='__main__':
    i=int(sys.argv[1]) if len(sys.argv)>1 else 0
    F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();S=[tuple(map(int,l.split())) for l in F[50*i+1:50*(i+1)]]
    Y=[];B=json.loads((H/f'pair49_C_subspace_caps_{i}.json').read_text())
    for m in range(3):Y.append(gen(S,B[m],m))
    (H/f'pair49_quota3_seven_thin_{i}.json').write_text(json.dumps(Y,separators=(',',':'))+chr(10))
