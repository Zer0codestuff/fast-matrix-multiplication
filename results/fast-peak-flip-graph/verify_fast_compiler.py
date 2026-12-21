#!/usr/bin/env python3
"""Exact binary checks for selective splitting and low-dimensional compensation."""
from collections import defaultdict
from itertools import product
import hashlib
import json
from pathlib import Path
import random


def support(v):
    while v:
        b=v & -v
        yield b.bit_length()-1
        v^=b


def image(table,x):
    out=0
    for j in support(x):out^=table[j]
    return out


def tsum(tape,D):
    rows=[0]*(D*D)
    for a,b,c in tape:
        li=list(support(b))
        for i in support(a):
            k=i*D
            for j in li:rows[k+j]^=c
    return rows


def xor_rows(*args):
    out=args[0].copy()
    for a in args[1:]:
        for i,v in enumerate(a):out[i]^=v
    return out


def exact_tensor(n):
    D=n*n
    rows=[0]*(D*D)
    for i,j,k in product(range(n),repeat=3):
        rows[(i*n+j)*D+j*n+k]=1<<(k*n+i)
    return rows


def square_power(seed,p,h):
    n=p**h
    for word in product(range(len(seed)),repeat=h):
        t=[]
        for leg in range(3):
            pairs=[(0,0)]
            for k in word:
                pairs=[(p*i+j//p,p*l+j%p) for i,l in pairs for j in support(seed[k][leg])]
            t.append(sum(1<<(n*i+j) for i,j in pairs))
        yield tuple(t)


def choose_features(anchors,codes,reserves,core,rng):
    assert len(anchors)==len(codes)
    H=max(v.bit_length() for v in codes)
    dims=[tuple(support(r)) for r in reserves]
    maps=[]
    for m in range(3):
        taken=set(core[m])
        for attempt in range(15):
            table=[sum(1<<j for j in dims[m] if rng.getrandbits(1)) for k in range(H)]
            vec=[a[m]^image(table,u) for a,u in zip(anchors,codes)]
            seen={u & reserves[m] for u in vec}
            if 0 not in seen and len(seen)==len(vec) and not (seen&taken):
                maps.append(table)
                taken.update(seen)
                break
        else: raise AssertionError((m,len(anchors)))
    return maps


def xor_poly(g,x):
    z=0
    for i in support(x):z^=g<<i
    return x | (z<<4)


def fast_example(n=8):
    D=n*n
    seed=list(zip((9,12,1,8,3,5,10),(9,1,10,5,8,3,12),(9,10,12,3,5,8,1)))
    assert tsum(seed,4)==exact_tensor(2)
    h=n.bit_length()-1
    background=list(square_power(seed,2,h))
    reference=exact_tensor(n)
    assert tsum(background,D)==reference
    J=(0,2); G=(1,3); spare=1; Bsec=(n,n+2); Csec=tuple(k*n for k in G)
    K=((0,0,0),(1,0,1),(1,1,0),(0,1,0),(1,1,1))
    core=[(1<<J[a],1<<Bsec[b],1<<Csec[c]) for a,b,c in K]
    QB={k:0 for k in range(D)}
    QC={k:0 for k in range(D)}
    for a,b,c in K:QB[J[a]*n+G[c]]^=1<<Bsec[b]
    for i in Bsec:QB[i]=1<<i
    for i in Csec:QC[i]=1<<i
    qb=[QB[i] for i in range(D)]
    qc=[QC[i] for i in range(D)]
    fortwo=[]
    native=[]
    des=[]
    cut=0
    t=h//2
    a=sum(bool(b&1) and bool(c&1) for _,b,c in seed)
    for A,B,C in background:
        b=image(qb,B);c=image(qc,C)
        if b and c:
            cut+=1
            fortwo.append((A,b,c))
            if B^b:
                native.append((A,B^b,C));des.append(1)
            if C^c:
                native.append((A,b,C^c));des.append(2)
        else:
            native.append((A,B,C));des.append(1 if not b else 2)
    assert 0<cut<=a**t*len(seed)**(h-t)
    assert tsum(fortwo,D)==tsum(core,D)
    assert xor_rows(tsum(native,D),tsum(core,D))==reference
    Ares=((1<<D)-1)^sum(1<<j for j in J)
    Bres=sum(1<<j for j,b in enumerate(qb) if not b)
    Cres=sum(1<<j for j,c in enumerate(qc) if not c)
    reserves=(Ares,Bres,Cres)
    assert min(x.bit_count() for x in reserves)>40
    rng=random.Random(1048573)
    labels=[(j<<1)|1 for j in range(len(native))]
    maps=choose_features(native,labels,reserves,[(),(),()],rng)
    marked=[]
    blocks=defaultdict(lambda:defaultdict(int))
    def error_term(e,leg,killed):
        free=[i for i in range(3) if i!=leg]
        col=killed if killed!=leg else free[-1]
        row=next(i for i in free if i!=col)
        for i in support(e[leg]):
            for j in support(e[row]):
                blocks[(leg,row,col,killed)][i*D+j]^=e[col]
    for z,(orig,label,killed) in enumerate(zip(native,labels,des)):
        f=tuple(image(table,label) for table in maps)
        v=tuple(x^y for x,y in zip(orig,f))
        marked.append(v)
        error_term((f[0],v[1],v[2]),0,killed)
        error_term((orig[0],f[1],v[2]),1,1)
        error_term((orig[0],orig[1],f[2]),2,2)
        assert not image(qb if killed==1 else qc,v[killed])
    corr=[];corr_kills=[]
    for (leg,row,col,killed),data in sorted(blocks.items()):
        for u,v in sorted(data.items()):
            if not v:continue
            i,j=divmod(u,D)
            e=[0,0,0];e[leg]=1<<i;e[row]=1<<j;e[col]=v
            assert not image(qb if killed==1 else qc,e[killed])
            corr.append(tuple(e));corr_kills.append(killed)
    direct=tsum(corr,D)
    assert direct==xor_rows(tsum(marked,D),tsum(native,D))
    assert xor_rows(tsum(marked,D),direct,tsum(core,D))==reference
    for m in range(16):
        if m.bit_count()<4:
            assert sum(1 for x in range(16) if x&m==m)%2==0
    stencil_codes=[]
    offsets=[]
    for g,anchor in enumerate(corr):
        basis=[xor_poly(g,1<<i) for i in range(4)]
        for x in range(1,16):
            code=xor_poly(g,x)
            assert code==image(basis,x)
            stencil_codes.append(code);offsets.append(anchor)
    assert len(set(stencil_codes))==len(stencil_codes)
    core_rays=[set(a & R for a in bank) for bank,R in zip(zip(*marked),reserves)]
    second=choose_features(offsets,stencil_codes,reserves,core_rays,rng)
    for i,(anchor,tag) in enumerate(zip(offsets,stencil_codes)):
        v=tuple(a^image(table,tag) for a,table in zip(anchor,second))
        killed=corr_kills[i//15]
        assert not image(qb if killed==1 else qc,v[killed])
    print(json.dumps(dict(test='seams_and_four_thin_error_groups',n=n,seed_count=len(seed),seed_prefix_survival=a,
                          background_count=len(background),cut=cut,bound_cut=a**t*len(seed)**(h-t),
                          anchors=len(native),correction_anchors=len(corr),stenciled_corrections=len(offsets),
                          all_Brent_positions=D**3,core_positions=len(K),
                          no_zero_or_parallel_ballast_pairs=3*((len(native)+len(offsets))*(len(native)+len(offsets)-1)//2),
                          actual_feature_dim_bound=[len(x) for x in maps],final_slots=len(marked)+len(offsets)+len(core),
                          check_hash=hashlib.sha256(repr(direct).encode()).hexdigest()),
                     sort_keys=True,separators=(',',':')))


def greedy_rows():
    # Tiny independent test of the proof's deterministic derandomization.
    # Forbidden scalar-vector equations encode a collection of shifted codewords.
    factors=(0,2,4,6,7)
    codes=(1,3,5,7,9)
    forbidden=list(zip(codes,factors))
    for i in range(len(codes)):
        for j in range(i):
            forbidden.append((codes[i]^codes[j],factors[i]^factors[j]))
    rows=[];sizes=[len(forbidden)]
    for i in range(6):
        counts=[sum((v&r).bit_count()%2==(u>>i&1) for v,u in forbidden) for r in range(16)]
        ix=min(range(16),key=counts.__getitem__)
        assert counts[ix]*2<=len(forbidden)
        forbidden=[(v,u) for v,u in forbidden if (v&ix).bit_count()%2==(u>>i&1)]
        rows.append(ix);sizes.append(len(forbidden))
    assert not forbidden
    shifted=[f^sum(((r&c).bit_count()%2)<<i for i,r in enumerate(rows)) for f,c in zip(factors,codes)]
    assert all(shifted) and len(set(shifted))==len(shifted)
    print(json.dumps(dict(test='deterministic_row_elimination',forbidden_counts=sizes,
                          exact_shifted=shifted),sort_keys=True,separators=(',',':')))


def optional_at47():
    seed=json.loads(Path(__file__).with_name('at47-mask.json').read_text())
    assert len(seed)==47 and tsum(seed,16)==exact_tensor(4)
    triples=[]
    for i,j,k in product(range(4),repeat=3):
        a=sum(bool(b&(1<<(4*j+k))) and bool(c&(1<<(4*k+i))) for _,b,c in seed)
        assert 1<=a<47
        triples.append(a)
    a=min(triples)
    print(json.dumps(dict(test='published_AT47_exact_prefix',positions=16**3,minimum_survivors=a,
                          maximum_survivors=max(triples),side=4,terms=47,
                          minimum_prefix_index=triples.index(a)),sort_keys=True,separators=(',',':')))


if __name__=='__main__':
    greedy_rows()
    fast_example()
    optional_at47()
