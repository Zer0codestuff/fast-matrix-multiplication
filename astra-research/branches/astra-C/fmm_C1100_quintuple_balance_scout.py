from fmm_C1099_quaternion_confluent_balance_scout import *

sizes=(5,1,1)
names,mat,rem_eta,check,choices=make(sizes)
diffs=[add(rem_eta[('eta',a,I,5)],mul(rem_eta[('eta',a,I,6)],-1)) for a in range(3) for I in combinations(range(5),3)]
assert all(d==diffs[0] for d in diffs)
stats=[]
get=lambda *n:{names.index(n):1}
_,reduce_base=reducer(mat.values())
for keep in (5,6):
    other=11-keep
    rows=[v for n,v in rem_eta.items() if n[-1]!=keep]
    branched,rem=reducer(rows)
    def zero(v):
        assert not rem(reduce_base(v)),rem(reduce_base(v))
    xi=get('xi',0,(0,1,2,3))
    e=get('eta',0,(0,1,2),keep)
    for x in range(3):
        for P in combinations(range(5),2):
            zero(add(get('d',x,P),mul(get('d',0,P),-1)))
        for I in combinations(range(5),3):
            zero(add(get('l',x,I),mul(xi,F(-1,3)),mul(e,F(1,3))))
            zero(add(get('eta',x,I,keep),mul(e,-1)))
            zero(get('eta',x,I,other))
        for J in combinations(range(5),4):
            zero(add(get('xi',x,J),mul(xi,-1)))
    for i in range(5):
        dsum=add(*(get('d',0,P) for P in combinations(range(5),2) if i in P))
        zero(add(get('u',i),dsum,mul(xi,F(1,2))))
    zero(add(get('u',keep),mul(xi,F(1,6)),mul(e,F(1,3))))
    zero(add(get('u',other),mul(xi,F(1,6)),mul(e,F(4,3))))
    # The 10 actual pair gaps plus one common ξ and one common e
    # suffice as exactly twelve free coordinates of the linear system.
    assert len(names)-len(mat)-len(branched)==12
    stats.append(dict(active_singleton=keep,nullity=12, asserted_all_formulas=True))
print(stats)
with open('C-FMM-1100-QUINTUPLE-BALANCE-CONTROLS.json','w') as f:json.dump(stats,f,indent=2)
