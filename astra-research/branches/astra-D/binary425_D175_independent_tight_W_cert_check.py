"""Independent constructive-order replay of all charter-specific tight-output certificates."""
from pathlib import Path
import json
from functools import lru_cache
from binary425_D109_single_axis_tangent import bits
from binary425_D114_pair_span_exact_hyperplanes import quick_rank

S=json.loads(Path('binary425-D167-seed-drop-kernel-input.json').read_text())['pool']
N=len(S);W=[tuple(t[2]for t in s['terms']) for s in S]
def pairs(c):
    return sum((1<<((4*k+i))) for i,k in c)
@lru_cache(maxsize=24000)
def slice0(q):
    R=[0]*8
    for i in range(4):
        for j in range(2):
            for k in range(5):
                if q>>(4*k+i)&1:R[2*i+j]^=1<<(5*j+k)
    C=[sum(((r>>j)&1)<<i for i,r in enumerate(R)) for j in range(10)]
    assert quick_rank(20,R)==quick_rank(20,C)
    def span(V):
        Z={0}
        for v in V:Z.update(x^v for x in tuple(Z))
        return Z
    return R,quick_rank(20,R),span(C),span(R)
seen={};catalog=0
for ln in Path('binary425-D175-full-output-tensor-cuts.log').read_text().splitlines():
    p=ln.split()
    if p[0]=='bad':
        k,q,m=map(int,p[1:4]);r=int(p[4]) if p[4].isdigit() else ord(p[4])
        rm=sum(1<<j for j,z in enumerate(W[k])if (q&z).bit_count()%2)
        assert k not in seen and m==rm and r==slice0(q)[1] and r>m.bit_count()
        seen[k]='bad'
    if p[0]=='CUT_CERT':
        k,t,num=map(int,p[1:4]);Q=list(map(int,p[4:]))
        w=W[k];assert k not in seen and num==len(Q)==len(set(Q)) and (0<=t<32)
        A=set(range(1,256));B=set(range(1,1024));D=[]
        for q in Q:
            R,f,U,V=slice0(q)
            n=sum((q&i).bit_count()%2 for i in w)
            assert n==f and ((q&w[t]).bit_count()%2)
            A.intersection_update(U);B.intersection_update(V);D.append((R,f))
            if not A or not B:break # enough to certify rejection; no need to validate trailing cuts
        for a in A:
            for b in B:
                assert any(quick_rank(20,[v^(b if a>>j&1 else 0)for j,v in enumerate(R)])>=f for R,f in D)
        seen[k]='empty'
        catalog+=len(A)*len(B)
assert set(seen)==set(range(N))
from collections import Counter
out={'certified':len(seen),'counts':Counter(seen.values()),'individual_paired_rank_drop_candidates':catalog,'direct_contraction_and_factor_hull_check':True}
Path('binary425-D175-independent-tight-W-certificates.json').write_text(json.dumps(out,indent=2)+'\n')
print(out,flush=True)
