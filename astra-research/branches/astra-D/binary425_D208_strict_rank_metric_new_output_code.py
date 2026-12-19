"""Fresh structured W candidate, not an actual bilinear decomposition absent further lift."""
from binary425_D109_single_axis_tangent import *
from pathlib import Path
from collections import Counter
import random,json
from binary425_D114_pair_span_exact_hyperplanes import quick_rank

def subspaces(d):
    S=[(1,())];seen={1}
    for V,C in S:
        for i in range(1,1<<d):
            if V>>i&1:continue
            u=V|sum(1<<(i^j) for j in bits(V))
            if u not in seen:seen.add(u);S.append((u,C+(i,)))
    return S[1:]
def line(u,v):return sum(u<<(j*4)for j in bits(v))
def lb(a,b):
    if not a or not b:return 0
    if a>b:a,b=b,a
    return (2*b if a==1 else (7*b+1)//2 if a==2 else (24*b+6)//5 if a==3 else 26 if b==4 else 32)
SUB=[([line(u,v)for u in U for v in V],len(U),len(V))
     for _,U in subspaces(4)for _,V in subspaces(5) if (len(U),len(V))!=(4,5)]
assert len(SUB)==24617
W0=[1<<i for i in range(20)]+[line(1<<i,31)for i in range(4)]+[line(15,1<<j)for j in range(5)]
def active(w,Q):
    return any((w&q).bit_count()%2 for q in Q)
def caps(W,Q):
    return sum(active(w,Q) for w in W)
def extra(a,b):return int(lb(a,b)+max(lb(4-a,5),lb(4,5-b))>32)
Z=[];a0=Counter();md=Counter()
for Q,a,b in SUB:
    c=caps(W0,Q);d=lb(a,b)+extra(a,b)-c
    a0[a,b,c]+=1
    if d>0:Z.append((Q,a,b,d));md[a,b,d]+=1
print('base length',len(W0),'mandatory deficits',len(Z),'max',max(z[3]for z in Z), 'hist',md,flush=True)
rng=random.Random(63159713)
def try_cert(W):
    if any(caps(W,Q)<d for Q,a,b,d in Z):return False
    return True
best=None;N=0;reports=[]
for seed in range(3000):
    W=[rng.randrange(1,1<<20)for _ in range(3)]
    report=[(a,b,d)for Q,a,b,d in Z if caps(W,Q)<d]
    if best is None or len(report)<best:
        best=len(report)
        reports.append({'Wextra':W,'deficits':best,'rows':Counter(report)})
        print('best',seed,best,Counter(report),flush=True)
    if not report:
        N+=1
        print('CANDIDATE',W,flush=True)
        Path('binary425-D208-new-W-strict-cap-candidate.json').write_text(json.dumps({'shape':[4,2,5],'W':W0+W,'extra':W},indent=2)+'\n')
        break
Path('binary425-D208-new-W-strict-cap-scout.json').write_text(json.dumps({'base':W0,'strict_rank_weight_proof':'20 entries,4 row parities,5 row-sum bits; nonzero independence gives a nonzero row xor when parity weight is tight','records':[{'Wextra':z['Wextra'],'deficits':z['deficits'],'rows':list(z['rows'].items())}for z in reports],'candidate_count':N},indent=2)+'\n')
