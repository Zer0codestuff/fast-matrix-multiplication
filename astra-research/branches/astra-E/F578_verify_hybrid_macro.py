from functools import lru_cache
from itertools import product
from math import isqrt,log2
import contextlib,io,json
with contextlib.redirect_stdout(io.StringIO()):
    from F573_verify_cyclic_mixed_scc import STRASSEN,check_tensor
check_tensor(STRASSEN)

w=lambda n:1+isqrt(n-1)
ceildiv=lambda n,d:(n+d-1)//d
tiles_checked=0
for r,k,c in product(range(1,8),repeat=3):
    widths=tuple(map(w,(r,k,c)))
    # All actual scalar triples belong to exactly one padded leaf; the extra
    # padded triples have a missing A/B input coordinate or ignored output.
    counts={}
    for bi,bj,bz in product(*(range(ceildiv(n,h)) for n,h in zip((r,k,c),widths))):
        for i,j,z in product(*(range(h) for h in widths)):
            a,b,d=bi*widths[0]+i,bj*widths[1]+j,bz*widths[2]+z
            if a<r and b<k and d<c:
                counts[a,b,d]=counts.get((a,b,d),0)+1
    assert len(counts)==r*k*c and all(x==1 for x in counts.values())
    tiles_checked+=len(counts)

@lru_cache(None)
def cost(n,s,cyclic):
    if n<=4:return n**3
    h=ceildiv(n,2)
    if s=='B' and not cyclic:
        return min(n**3,7*cost(h,'B',False))
    other='A' if s=='B' else 'B'
    m=w(h)
    return min(n**3,6*cost(h,s,cyclic) + ceildiv(h,m)**3*cost(m,other,cyclic))
values=[]
for d in (16,32,64,128,256,512):
    values.append((d,*[log2(cost(2**d,s,cyclic))/d
                         for s,cyclic in (('A',False),('B',False),('A',True),('B',True))]))
assert abs(values[-1][1]-(3+log2(7))/2)<.01
assert abs(values[-1][2]-log2(7))<.01
assert abs(values[-1][3]-3)<.03
print(json.dumps({'Brent_eq':64,'tiling_valid_triples':tiles_checked,
                  'dyadic_log_price_columns':['bits','A_oneway','B_oneway','A_cyclic','B_cyclic'],
                  'samples':values},indent=2))
