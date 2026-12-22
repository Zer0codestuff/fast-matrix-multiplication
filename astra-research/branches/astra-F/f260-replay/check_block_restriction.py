#!/usr/bin/env python3
from fractions import Fraction as Q
import itertools, json, random

def rank(rows, p):
    b = {}
    for rr in rows:
        rr = list(rr)
        for i in range(len(rr)):
            x=rr[i]
            if not x:
                continue
            if i not in b:
                b[i] = [v*pow(x,-1,p)%p for v in rr]
                break
            rr = [(v-x*u)%p for v,u in zip(rr,b[i])]
    return len(b)

rng = random.Random(16032)
case_count=point_count=0
for p,blocks,trials in [(2,(3,3),64),(2,(1,4,3),40),(3,(2,2),32),(5,(1,2),24)]:
    N=sum(blocks)
    ends=list(itertools.accumulate((0,)+blocks))
    for k in range(trials):
        # Column j lists the physical coordinates of the vector dual to
        # basis form j; thus vanishing outside J means x is in their span.
        if k==0:
            columns=[tuple(int(i==j) for i in range(N)) for j in range(N)]
        else:
            while True:
                columns=[tuple(rng.randrange(p) for _ in range(N)) for _ in range(N)]
                if rank(columns,p)==N: break
        t=[rng.randrange(d+1) for d in blocks]
        J=set()
        for i,ti in enumerate(t):
            lo,hi=ends[i:i+2]
            # Deliberately use exhaustive choice, independent of proof's
            # unspecified selection algorithm.
            J.update(next(S for S in itertools.combinations(range(N),ti)
                          if rank([columns[j][lo:hi] for j in S],p)==ti))
        assert len(J)<=sum(t)
        J=sorted(J)
        total=p**len(J)
        zero=[0]*len(blocks)
        seen=set()
        sum_slice_rank=0
        # Extra random linear forms, represented by coordinates in the bank
        # basis. Their enumerated activity is exactly the expected count.
        extra=[[rng.randrange(p) for _ in J] for _ in range(2*N)]
        active=[0]*len(extra)
        for u in itertools.product(range(p),repeat=len(J)):
            x=tuple(sum(a*columns[j][i] for a,j in zip(u,J))%p for i in range(N))
            assert x not in seen; seen.add(x)
            for i,d in enumerate(blocks):
                lo,hi=ends[i:i+2]
                if not any(x[lo:hi]): zero[i]+=1
                else: sum_slice_rank+=d
            for z,coeff in enumerate(extra):
                if sum(a*v for a,v in zip(u,coeff))%p: active[z]+=1
        proj=[rank([columns[j][ends[i]:ends[i+1]] for j in J],p) for i in range(len(blocks))]
        assert all(z==total//p**di and di>=ti for di,ti,z in zip(proj,t,zero)), (p, blocks, J, total, proj, t, zero)
        assert Q(sum_slice_rank,total)>=sum(d*(1-Q(1,p**ti)) for d,ti in zip(blocks,t))
        assert all(a==0 or Q(a,total)==1-Q(1,p) for a in active)
        point_count+=total; case_count+=1

rows=[]
for d in [2,3,30,330,7590]:
    v,t=max((1-Q(t,d)+2*(1-Q(1,2**t)),t) for t in range(d+1))
    rows.append(dict(d=d,t=t,ratio=str(v),decimal=round(float(v),10)))
assert Q(rows[-1]['ratio'])>Q(1499,500)
print(json.dumps(dict(status='PASS',basis_block_cases=case_count,restricted_vectors=point_count,ratios=rows),indent=2))
