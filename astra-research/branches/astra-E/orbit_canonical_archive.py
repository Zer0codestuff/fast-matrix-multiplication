"""E05 compress certified rational decompositions by exact residual vertex orbits."""
from collections import Counter
from itertools import product
import gzip, json, hashlib
from pathlib import Path
from paired_permutation_audit import (loaded, original_indices, perm_for, index_maps, transform)


def shell(groups,d,rem):
    out=[]
    for C in groups:
        for a,b in zip(C,C[1:]):
            v=perm_for(rem,{a:b,b:a,a+d:b+d,b+d:a+d},d)
            assert v is not None
            out.append((a,b,index_maps(v)))
    return out


def orbits(T,shells):
    lookup={w:i for i,w in enumerate(T)}
    assert len(lookup)==len(T) # true for the supplied normalized weighted schemes
    roots=list(range(len(T)))
    def rep(i):
        while roots[i]!=i:roots[i]=roots[roots[i]];i=roots[i]
        return i
    for a,b,maps in shells:
        cache=[{}, {}, {}]
        for i,w in enumerate(T):
            t=transform(w,maps,cache)
            assert t in lookup
            x,y=rep(i),rep(lookup[t]);roots[max(x,y)]=min(x,y)
    ag=Counter(rep(i) for i in range(len(T)))
    return sorted(ag.items())


def canonical_coeff_counts(groups,rem,d):
    cols=[{x:i for C in groups if len(C)>1 for i,x in enumerate(C)} for v in rem]
    active=[C for C in groups if len(C)>1]
    # Burnside generating polynomial for cycle-type fixed point counts in each
    # active paired label group. Each role fixes exactly two coords per fixed
    # label for groups passing this source test.
    coef=[1];fixed=[len(x) for x in rem]
    for C in active:
        for j in range(3):
            assert all(x in rem[j] and x+d in rem[j] for x in C)
            fixed[j]-=2*len(C)
        n=len(C)
        def fact(v):
            q=1
            for i in range(2,v+1):q*=i
            return q
        def binomial(n,k):return fact(n)//(fact(k)*fact(n-k))
        def der(n):
            return sum((-1)**i*(fact(n)//fact(i)) for i in range(n+1))
        law=[binomial(n,j)*der(n-j) for j in range(n+1)]
        assert sum(law)==fact(n)
        conv=[0]*(len(coef)+len(law)-1)
        for i,x in enumerate(coef):
            for j,y in enumerate(law):conv[i+j]+=x*y
        coef=conv
    nominal=sum(w*((fixed[0]+2*v)*(fixed[1]+2*v)*(fixed[2]+2*v))**2 for v,w in enumerate(coef))
    assert nominal%sum(coef)==0
    return nominal//sum(coef),sum(coef),fixed


def archive(path,recipe,record):
    d=recipe['n']//2;remain=original_indices(recipe);groups=record['paired_vertex_components']
    dims,T=loaded(path);sh=shell(groups,d,remain);O=orbits(T,sh)
    nf,group_order,num_fixed=canonical_coeff_counts(groups,remain,d)
    # Gzip patch stores witnesses, exact weighted records, and canonical order
    # independenty of the original compressed row ordering.
    payload=dict(format=dims,rank=len(T),source_sha256=recipe['sha256'],
                 paired_groups=groups,original_axes=remain,block_half_size=d,
                 original_reference=path.name,reps=[[i+1,sz,T[i]] for i,sz in O])
    raw=json.dumps(payload,separators=(',',':'),ensure_ascii=True).encode()+b'\n'
    store=Path(__file__).with_name(path.name.replace('.txt.gz','.orbits.json.gz'))
    store.write_bytes(gzip.compress(raw,mtime=0))
    # Independently expand the archive (do not reuse union-find memberships).
    P=json.loads(gzip.decompress(store.read_bytes()))
    gens=[x for _,_,x in shell(P['paired_groups'],P['block_half_size'],P['original_axes'])]
    union=set(); sizes=[]; cache=[[{}, {}, {}] for _ in gens]
    for i,expect,vec in P['reps']:
        term=(tuple(tuple(tuple(w) for w in row) for row in vec[0]),vec[1],vec[2]);look={term};head=[term]
        for w in head:
            for g,c in zip(gens,cache):
                t=transform(w,g,c)
                if t not in look:look.add(t);head.append(t)
        assert len(look)==expect and not union.intersection(look)
        union.update(look);sizes.append(len(look))
    assert union==set(T)
    s=1
    for v in dims:s*=v*v
    return dict(file=path.name,rank=len(T),group_order=group_order,group_adjacency_generators=len(gens),
                representatives=len(O),term_orbit_histogram=dict(sorted(Counter(sizes).items())),
                expanded_exact_weighted_multiset=True,raw_coefficient_equations=s,
                distinct_coefficient_orbits=nf,fixed_coordinate_counts=num_fixed,
                bytes_source_gzip=path.stat().st_size,bytes_orbit_gzip=store.stat().st_size,
                archive_sha256=hashlib.sha256(raw).hexdigest(),archive=store.name)


if __name__=='__main__':
    root=Path(__file__).resolve().parents[3];src=root/'schemes'
    recipes=json.load(gzip.open(root/'recipes.json.gz','rt'))
    audit=json.loads(Path(__file__).with_name('paired-permutation-audit.json').read_text())['weighted_orbit_audit']
    selection=[audit[0],audit[-2],audit[-1]]
    print(json.dumps({'archives':[archive(src / r['file'],recipes[r['file']],r) for r in selection]},indent=2))
