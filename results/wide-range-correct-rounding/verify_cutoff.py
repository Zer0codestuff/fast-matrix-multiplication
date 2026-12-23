from collections import Counter, defaultdict
from itertools import product
from random import Random
import json

seed=261223103
rng=Random(seed)
stats=Counter()

def shift(x,y,z):
    return x+(1<<201), y+(1<<201), z+(1<<202)

def first_positive(x,y,z):
    x,y,z=shift(x,y,z)
    assert min(x,y,z)>=0
    hits=[]
    for r in range(max(x,y,z).bit_length()):
        if (x>>(r+1))+(y>>(r+1))==z>>(r+1):
            u,v,w=((s>>r)&1 for s in (x,y,z))
            if u+v-w>=1:
                hits.append(r)
    return hits

def badpatterns(x,y,z):
    x,y,z=shift(x,y,z)
    H=max(x,y,z).bit_length()
    if (x^y^z)&1:
        yield (0,0,(x&1,y&1,z&1))
    for k in range(H):
        bits=tuple((s>>k)&3 for s in (x,y,z))
        a,b,d=bits
        c=(a^b^d)&1
        e=((a^b^d)>>1)&1
        if (a&1)+(b&1)+c!=(d&1)+2*e:
            yield (1,k,bits)

for x,y,z in product(range(-12,13),repeat=3):
    assert len(first_positive(x,y,z))==int(x+y>z)
    assert bool(set(badpatterns(x,y,z)))==(x+y!=z)
    stats["signed_prefix_and_carry_exhaustive"]+=1

# Small independent chart fixtures: no sparse-listing optimization is used.
codes=((4,53,19),(8,73,17))
rads=tuple(2*g for g,_,_ in codes)
Q=rads[0]*rads[1]
def af(x):
    return tuple(g*((b*x)%r)//r for g,r,b in codes)
def pack(u):
    r=0;b=1
    for p,g in zip(u,rads):
        r+=b*p;b*=g
    return r
def lift_options(z):
    h=af(z)
    return [pack(tuple((v+o)%g + d*g for v,o,d,(g,_,_) in zip(h,off,carry,codes)))
            for off in product((0,-1),repeat=len(codes))
            for carry in product((0,1),repeat=len(codes))]

large=2**163
for f in range(24):
    n=(2,3,4,5,7,9,10,12)[f%8]
    seq=tuple(range(-10,11))+ (large, -large, large+7, -large-11, 3*large,2**160)
    X=[[rng.choice(seq) for k in range(n)] for i in range(n)]
    Y=[[rng.choice(seq) for j in range(n)] for k in range(n)]
    if f%2==0:
        X[0]=[0]*n
        for k in range(n):Y[k][0]=0
    Z=[[X[i][(i+j)%n]+Y[(i+j)%n][j]+rng.choice((0,0,0,1,-1,7,-13))
        for j in range(n)] for i in range(n)]
    if f%2==0:Z[0][0]=0
    ml=[[rng.randrange(10)!=0 for k in range(n)] for i in range(n)]
    mr=[[rng.randrange(10)!=0 for j in range(n)] for k in range(n)]
    A=[[rng.randint(-2**79,2**79) for k in range(n)] for i in range(n)]
    B=[[rng.randint(-2**68,2**68) for j in range(n)] for k in range(n)]
    mod=(511,2**103+1,231424)[f%3] # odd is unnecessary for this equality subroutine
    ix=[[pack(af(X[i][k])) for k in range(n)] for i in range(n)]
    iy=[[pack(af(Y[k][j])) for j in range(n)] for k in range(n)]
    wants=[[lift_options(Z[i][j]) for j in range(n)] for i in range(n)]
    for i,j in product(range(n),repeat=2):
        residual=0
        patterns=defaultdict(list)
        genuine=set()
        fault=set()
        pre=defaultdict(int)
        direct_cut=0
        via_eq=0
        for k in range(n):
            x,y,z=X[i][k],Y[k][j],Z[i][j]
            select=ml[i][k] and mr[k][j]
            w=A[i][k]*B[k][j]
            if select:
                direct_cut+=w*(x+y>=z)
                via_eq+=w*(int(x+y==z)+len(first_positive(x,y,z)))
            pos=(ix[i][k]+iy[k][j])%Q
            hit=wants[i][j].count(pos)
            assert hit in (0,1)
            if x+y==z:assert hit==1
            if not select:continue
            pre[pos]+=w
            if x+y==z:genuine.add(k)
            if hit and x+y!=z:
                fault.add(k)
                for bad in badpatterns(x,y,z):patterns[bad].append(k)
            assert len(first_positive(x,y,z))==int(x+y>z)
            stats["signed_wide_triple_partitions"]+=1
        for (c,k,(x,y,z)),v in patterns.items():
            sx,sy,sz=shift(X[0][0],Y[0][0],Z[i][j])
            if c==0:
                mask=1
                assert z==sz&mask
            else:
                mask=3<<k
                assert z==((sz&mask)>>k)
            if c==0:k=0
            exact=[]
            for g in range(n):
                xx,yy,zz=shift(X[i][g],Y[g][j],Z[i][j])
                pos=(ix[i][g]+iy[g][j])%Q
                if ml[i][g] and mr[g][j] and pos in wants[i][j] and                     ((xx&mask)>>k)==x and ((yy&mask)>>k)==y:
                    exact.append(g)
            assert exact==v
        listed=[k for v in patterns.values() for k in v]
        assert set(listed)==fault and not (set(listed)&genuine)
        assert direct_cut%mod==via_eq%mod
        weighted_short=sum(pre[q] for q in wants[i][j])
        for k in set(listed):weighted_short-=A[i][k]*B[k][j]
        assert weighted_short%mod==sum(A[i][k]*B[k][j] for k in genuine)%mod
        stats["weighted_equality_outputs"]+=1
        stats["deduplicated_false_passes"]+=len(fault)
        stats["raw_false_witnesses"]+=len(listed)
        stats["true_passes"]+=len(genuine)
assert stats["deduplicated_false_passes"]>0
assert stats["raw_false_witnesses"]>stats["deduplicated_false_passes"]
from fractions import Fraction as F
p=F(".31801111")
cost=(F(9,4)+4*p/3,F(9,4)+p,3-p,F("2.85429"))
assert max(cost)==cost[-1]<F("2.85430")
out=dict(stats)
out["rates"]=[str(x) for x in cost]
out["seed"]=seed
print(json.dumps(out,sort_keys=True,indent=2))
