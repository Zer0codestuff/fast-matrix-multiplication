from fractions import Fraction as Q
import itertools,random,json
from pathlib import Path
import runpy
base=Path(__file__).parent/"hypergraph_verify.py"
d=runpy.run_path(str(base)); vec=d["vec"]; rank=d["rank"]; all_subsets=d["all_subsets"]; valid_edges=d["valid_edges"]
rng=random.Random(8224)
cases=critical=splitchecks=stars=bracket=0
for k in range(3,7):
 V=(1<<k)-1; es=valid_edges(k)
 for j in range(512):
    target=rng.randrange(1,V)
    allowed=[e for e in es if e&target and e&(V^target)]
    pair=rng.choice([e for e in allowed if e.bit_count()==2])
    heavy=[(pair,1)]+[(e,rng.randint(1,3)) for e in allowed if rng.randrange(7)==0]
    L=sum(w for e,w in heavy); L2=sum(w for e,w in heavy if e.bit_count()==2)
    graphs=[[(e,rng.randint(1,2)) for e in es if rng.randrange(5)==0] for _ in range(1+j%4)]
    cuts={S:vec(graphs,S,V) for S in range(1,V) if all(e&S and e&(V^S) for e,w in heavy)}
    M=max(map(rank,cuts.values()))
    Hmax=Q(0); lb=Q(0)
    for P,cp in cuts.items():
        if rank(cp)!=M: continue
        for C in all_subsets(V^P):
            if cuts.get(C)!=cp: continue
            F=V^P^C; critical+=1
            assert all(e&P and e&C for e,w in heavy)
            for U in all_subsets(F):
                assert cuts[P|U]==cuts[P|(F^U)]==cp
                splitchecks+=1
            h=[]
            for g in graphs:
                left={x:0 for x in d["masks"](k) if x.bit_count()==1 and x&F}
                right=left.copy()
                for e,w in g:
                    p=bool(e&P); c=bool(e&C); f=e&F
                    if p and c: continue
                    if p and f: assert f.bit_count()==1; left[f]+=w
                    elif c and f: assert f.bit_count()==1; right[f]+=w
                    elif f: assert f.bit_count()<=1
                assert left==right
                stars+=sum(v>0 for v in left.values())
                h.append(sum(left.values()))
            H=sum(Q((1<<x)*y,M) for x,y in zip(cp,h))
            Ac=sum(w for e,w in heavy if not e&F)
            assert L2<=Ac<=L
            Hmax=max(Hmax,H); lb=max(lb,H*H/(4*Ac))
    assert lb<=Hmax*Hmax/(4*L2)
    if L==L2: assert lb==Hmax*Hmax/(4*L2)
    bracket+=1; cases+=1
nspan=0
for k,x,y in itertools.product(range(2,9),range(1,20),range(1,20)):
    delta=Q(x,100)**2; D=1-delta; s=Q(y,25)**2
    cross=Q(x,100)*Q(y,25)
    # 4k sqrt(delta*s) <= D s/2 + 8 k² delta/D
    assert 4*k*cross<=D*s/2+8*k*k*delta/D
    nspan+=1
print(json.dumps({"anchored_hypergraph_cases":cases,"critical_partitions":critical,"compatible_middle_splits":splitchecks,"balanced_star_vertices":stars,"leading_brackets":bracket,"span_absorption":nspan},sort_keys=True,indent=2))
