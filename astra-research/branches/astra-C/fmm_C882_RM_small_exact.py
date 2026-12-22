"""Exact nullspace minimum-support replay of degree-d Boolean evaluation."""
from itertools import combinations

def check(L,d):
    N=1<<L
    tests=[sum(1<<j for j in c) for e in range(d+1) for c in combinations(range(L),e)]
    rows=[sum(1<<x for x in range(N) if x&s == s) for s in tests]
    piv=[];k=0
    for j in range(N):
        i=next((i for i in range(k,len(rows)) if (rows[i]>>j)&1),None)
        if i is None:continue
        rows[i],rows[k]=rows[k],rows[i]
        for x in range(len(rows)):
            if x!=k and (rows[x]>>j)&1:rows[x]^=rows[k]
        piv.append(j);k+=1
    free=[j for j in range(N) if j not in piv]
    null=[(1<<j)|sum(1<<p for p,u in zip(piv,rows) if (u>>j)&1) for j in free]
    tag=0;minwt=N
    for next_step in range(1,1<<len(null)):
        tag^=null[(next_step&-next_step).bit_length()-1]
        assert tag
        minwt=min(minwt,tag.bit_count())
    assert minwt==1<<(d+1)
    print("ell",L,"degree",d,"rows",len(tests),"dual nullity",len(null),"min support",minwt)

check(4,1)
check(5,2)
check(6,3)
