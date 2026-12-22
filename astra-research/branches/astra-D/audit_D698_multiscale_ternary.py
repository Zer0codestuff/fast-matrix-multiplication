"""Small exact independent D698 module replay; no condenser implementation."""
from itertools import combinations
from functools import reduce
from operator import xor
from random import Random
import json

def mul(a,b):
    v=0
    while b:
        if b&1:v^=a
        a<<=1
        if a&16:a^=19
        b>>=1
    return v
M=[[mul(a,b) for b in range(16)] for a in range(16)]
assert all(len(set(M[a]))==16 for a in range(1,16))
def tag(d,g):
    powers=[1]
    for _ in range(1,d):powers.append(M[g][powers[-1]])
    u=0
    for z in range(2*d):
        v=0
        for b in reversed(powers):v=M[v][z]^b
        u|=v<<(4*z)
    return u

# Low-weight toy rows are exact: a minority branch on a varying bit
# halves the surviving support, so <=floor(log2 m) bits isolate a point.
rng=Random(20261221)
replay=[]
for k in (3,4,6,8):
    scales=[1<<i for i in range((k-1).bit_length()+1)]
    s={d:min(k, (2*k+d-1)//d) for d in scales}
    r=(k+2).bit_length()-1
    ell=3*r+1
    Q=1<<ell
    h=Q-1
    tag_rows={d:[tag(d,g) for g in range(16)] for d in scales}
    S={d:[w for w in range(Q) if w.bit_count()<=(s[d]+1).bit_length()-1] for d in scales}
    info=dict(k=k,node_bits=ell,scales=scales,distance_tests=0,
              integer_relations=0,relations_by_distinct_tags={},
              integer_signed_moments=0,special_shear_values=0)
    for d in scales:
        for t in range(1,d+1):
            for xx in combinations(tag_rows[d],t):
                assert reduce(xor,xx).bit_count()>=d+1
                info["distance_tests"]+=1
    for t in range(1,k+1):
        for trial in range(200):
            g=rng.sample(range(16),t)
            m=rng.randint(t,k)
            active=g+rng.choices(g,k=m-t)
            d=next(d for d in scales if d>=t)
            groups={gi:[] for gi in g}
            for gi,x in zip(active,rng.sample(range(1,Q),m)):
                groups[gi].append((x,rng.choice((-17,-8,-3,-1,1,2,5,11))))
            few=min(g,key=lambda gi:len(groups[gi]))
            w=next(w for w in S[d] if sum(a*((w&x).bit_count()%2) for x,a in groups[few]))
            beta={gi:sum(a*((w&x).bit_count()%2) for x,a in groups[gi]) for gi in g}
            Y=[sum(beta[gi]*((tag_rows[d][gi]>>j)&1) for gi in g) for j in range(8*d)]
            nz=[j for j,y in enumerate(Y) if y]
            assert len(nz)>=d+1
            # Adversarially suppress one currently nonzero site for each tag.
            # Add the (possibly signed) coordinate anchor on the same site.
            Y2=Y[:]
            for gi,j in zip(g,nz):
                Y2[j]+=sum(a for x,a in groups[gi])-beta[gi]*((tag_rows[d][gi]>>j)&1)
            assert any(Y2)
            info["integer_relations"]+=1
            info["relations_by_distinct_tags"][t]=info["relations_by_distinct_tags"].get(t,0)+1
    allw=sorted(set(sum(S.values(),[])))
    # Check actual Z signed sums including a suppression on a fixed tag.
    for trial in range(100):
        g=rng.randrange(16)
        legs=[]
        for i in range(3):
            d=rng.choice(scales)
            j=rng.randrange(8*d)
            w=rng.choice(S[d])
            active=(tag_rows[d][g]>>j)&1
            suppress=rng.randrange(4)==0
            base=rng.choice((-1,1)) if suppress else 0
            legs.append((base,0 if suppress else active,w))
        vals=[]
        for x in range(Q):
            v=1-2*((h&x).bit_count()%2)
            for base,b,w in legs:
                q=base+b*((w&x).bit_count()%2)
                assert q in (-1,0,1)
                v*=q
            vals.append(v)
        assert sum(vals)==0 and vals[0]==-sum(vals[1:])
        info["integer_signed_moments"]+=1
    # Superpose the exact integer first-reduction circuit shear; a shared
    # chosen frequency becomes its free pivot. Other coordinates remain 0,±1.
    wp=1; xs=1
    for w in allw:
        bitstar=(w&xs).bit_count()%2
        for x in range(Q):
            bp=(wp&x).bit_count()%2
            val=(w&x).bit_count()%2-bitstar*bp if w!=wp else bp
            assert val in (-1,0,1)
            if x==xs: assert val==(w==wp)
            info["special_shear_values"]+=1
    # D697 Walsh cosets, exact finite transform on a q-point affine coset.
    q=1<<(k.bit_length()-1)
    for v in range(1,q):
        sp=[]
        for w in range(Q):
            z=sum((-1)**(((v&u).bit_count()+(w&(q+u)).bit_count())%2) for u in range(q))
            if z:sp.append(w)
        assert len(sp)==Q//q and all(w%q==v for w in sp)
    info["arbitrary_erasure_obstruction_cosets"]=q-1
    replay.append(info)
print(json.dumps(replay,indent=2))
