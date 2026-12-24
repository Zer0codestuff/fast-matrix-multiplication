#!/usr/bin/env python3
"""Exact finite coefficient, incidence, collision and rate checks."""
from itertools import product, combinations
from collections import Counter, defaultdict
from fractions import Fraction
from math import prod
import random, json

def rotate(x):
    return x[1:]+x[:1]

def buckets(m,q):
    out=[]
    for x in product(range(q),repeat=m):
        if len(set(x))<m:
            out.append((x,))
        else:
            p=x.index(max(x))
            if p%2: out.append((x,rotate(x)))
            elif p==m-1 and m%2: out.append((x,))
    return tuple(out)

def row(x,b):
    return x[:b]+x[b+1:]

def rank_terms(m,q,kind):
    cs=buckets(m,q)
    D=[(1,(x,)) for x in product(range(q),repeat=m)]
    if kind=='L': return [(1,c) for c in cs]
    return D+[(-1,c) for c in cs]

def shift_terms(m,q,kind):
    out=[]
    for c in buckets(m,q):
        if len(c)==1:
            if kind=='L': out.append((1,(c[0],)*m))
            continue
        x,y=c
        for bits in product(range(2),repeat=m):
            if kind=='H' and len(set(bits))==1: continue
            out.append((1 if kind=='L' else -1,tuple(c[b] for b in bits)))
    return out

def coeff_rank(m,q,kind):
    cnt=Counter()
    for sign,c in rank_terms(m,q,kind):
        for xs in product(c,repeat=m): cnt[xs]+=sign
    return {x:v for x,v in cnt.items() if v}

def coeff_shift(m,q,kind):
    cnt=Counter()
    for sign,xs in shift_terms(m,q,kind): cnt[xs]+=sign
    return {x:v for x,v in cnt.items() if v}

orbit_count=inc_count=coeff_count=0
for m in range(2,6):
    for q in range(2,5):
        cs=buckets(m,q)
        allx=set(product(range(q),repeat=m))
        flat=[x for c in cs for x in c]
        assert len(flat)==len(allx) and set(flat)==allx
        orbit_count+=len(flat)
        for c in cs:
            if len(c)==2:
                assert len(set(c[0]))==m and c[0].index(max(c[0]))%2
                assert c[1]==rotate(c[0])
        for kind in ('L','H'):
            r=coeff_rank(m,q,kind)
            k=coeff_shift(m,q,kind)
            assert r==k
            coeff_count+=len(r)
            if kind=='H':
                for xs in r:
                    x=next(z for z in xs if len(set(z))==m and z.index(max(z))%2)
                    y=rotate(x)
                    assert set(xs)=={x,y}
                    bits=[int(z==y) for z in xs]
                    assert any(bits[b] and not bits[(b+1)%m] for b in range(m))
            for b in range(m):
                counts=Counter()
                terms=rank_terms(m,q,kind)
                for ci,(_,c) in enumerate(terms):
                    seen=set()
                    for x in c:
                        j=row(x,b)
                        assert j not in seen; seen.add(j)
                        counts[j]+=1
                        inc_count+=1
                assert len(counts)==q**(m-1)
                assert all(x==q*(1 if kind=='L' else 2) for x in counts.values())

# Literal product bicliques partition each incidence tuple. Use both tagged H family
# and L, and vary which digit is row-fixed. Check common S/J and unique lookup.
biclique_edges=0
for m,q in ((2,2),(3,3),(4,2)):
    lists=[rank_terms(m,q,'L'),rank_terms(m,q,'H')]
    for b in range(m):
        incidence=[]
        for terms in lists:
            edge={(ci,row(x,b)):x for ci,(_,c) in enumerate(terms) for x in c}
            incidence.append(edge)
        for f in (0,1):
            other=1-f
            e0,e1=incidence[f],incidence[other]
            neighbors=defaultdict(list); support=defaultdict(list)
            for c,j in e0: neighbors[j].append(c)
            for c,j in e1: support[c].append(j)
            seen=set()
            for j0,ss in neighbors.items():
                for c1,jj in support.items():
                    for c0,j1 in product(ss,jj):
                        edge=((c0,j0),(c1,j1))
                        assert edge not in seen
                        seen.add(edge)
                        assert (c0,j0) in e0 and (c1,j1) in e1
                        biclique_edges+=1
            assert len(seen)==len(e0)*len(e1)

# Heterogeneous cycle shifts: actual omitted digit coordinate of each original
# factor. Verify merging fixed disjoint pairs, disjoint free word positions despite
# additional collisions, and attaching every binary mask to an unaffected group.
rng=random.Random(231224)
free_words=mask_checks=matching_cases=0
for m in range(4,17):
    t=2*m+1
    reps=list(range(m))
    edges=[list(range(0,m-1,2)),list(range(1,m-1,2)),[m-1]]
    if m%2==0:
        edges[1].append(m-1); edges[2]=[]
    colors=[(b%2 if m%2==0 or b<m-1 else 2) for b in range(m)]
    assert all(colors[b]!=colors[(b+1)%m] for b in range(m))
    for trial in range(20):
        d=32+trial
        patterns=[]
        for z in range(d):
            if trial%3==0:
                cut=(z+trial)%m
                p=[0]*m
                p[cut]=1
            else:
                p=[rng.randrange(2) for _ in range(m)]
            patterns.append(p)
        omissions=[[((b+p[b])%m if b<m else b) for b in range(t)] for p in patterns]
        cnt=[sum(p[b] and not p[(b+1)%m] for p in patterns) for b in range(m)]
        dd=sum(cnt)
        if not dd: continue
        M=max(edges,key=lambda es:sum(cnt[b] for b in es))
        weights=sorted((cnt[b],b) for b in M)[::-1]
        r=next(i for i,(w,b) in enumerate(weights,1) if Fraction(w)>=Fraction(dd,3*2**i))
        sel=[b for w,b in weights[:r]]
        groups=[(b,(b+1)%m) for b in sel]
        used={x for g in groups for x in g}
        assert len(used)==2*r
        groups.extend((b,) for b in range(t) if b not in used)
        words=[]
        owners={}
        for gi,g in enumerate(groups):
            free=[]
            for z in range(d):
                if len(g)==2:
                    if omissions[z][g[0]]!=omissions[z][g[1]]: continue
                elif g[0]<m and z%3!=colors[g[0]]: continue
                coord=omissions[z][g[0]]
                assert all(omissions[z][p]==coord for p in g)
                key=(z,coord)
                assert key not in owners
                owners[key]=gi; free.append(key)
            assert free
            words.append(free)
            free_words+=len(free)
        for gi,g in enumerate(groups):
            assert all(all(omissions[z][p]==coord for p in g) for z,coord in words[gi])
        for z in range(d):
            for a,b in combinations(range(m),2):
                bad={owners[k] for k in ((z,a),(z,b)) if k in owners}
                chosen=next(gi for gi in range(len(groups)) if gi not in bad)
                assert (z,a) not in words[chosen] and (z,b) not in words[chosen]
                mask_checks+=1
        matching_cases+=1

# Small FULL polynomial values on nonseparable arbitrary integer arrays.
# Each bank reads multiple factors, and all words use actual reindexed tuples.
contract_checks=0
for m,t,q,d in ((2,4,2,2),(3,5,3,2),(4,4,4,1)):
    n=q**d
    G=[tuple(p for p in range(t) if p%m==b) for b in range(m)]
    # representatives are p=b (first m). Hash-like nonseparable actual input.
    def f(p,x):
        rest=x[:p]+x[p+1:]
        return ((sum((i+2+3*p)*v*v for i,v in enumerate(rest))+prod(v+1 for v in rest)+p)%13)-6
    def bank(b,x):
        return prod(f(p,x) for p in G[b])
    def full_tuple(rep_digits,other):
        vals=tuple(sum(rep_digits[z][b]*q**z for z in range(d)) for b in range(m))
        return vals+other
    literal=sum(prod(f(p,x) for p in range(t)) for x in product(range(n),repeat=t))
    total1=total2=0
    for kinds in product(('L','H'),repeat=d):
        ranklist=[rank_terms(m,q,k) for k in kinds]
        shiftlist=[shift_terms(m,q,k) for k in kinds]
        v1=v2=0
        for entries in product(*ranklist):
            sign=prod(a for a,c in entries)
            cc=[c for a,c in entries]
            for other in product(range(n),repeat=t-m):
                projected=prod(sum(bank(b,full_tuple(views,other)) for views in product(*cc)) for b in range(m))
                v1+=sign*projected
        for entries in product(*shiftlist):
            sign=prod(a for a,c in entries)
            for other in product(range(n),repeat=t-m):
                v2+=sign*prod(bank(b,full_tuple([c[b] for a,c in entries],other)) for b in range(m))
        assert v1==v2
        total1+=v1; total2+=v2
        contract_checks+=1
    assert total1==total2==literal

# Multi-cycle exact projection ledger: arbitrary factors on full words, independent
# actual visible-row bicliques for each cycle, and H carries signed rank tags.
from math import isqrt
multi_projection_values=multi_contract_checks=multi_omission_checks=0
for m,h,t,q,d in ((2,2,5,2,2),(3,2,7,3,1)):
 n=q**d
 G=[tuple(p for p in range(t) if p%m==b) for b in range(m)]
 def raw(p,x):
    rest=x[:p]+x[p+1:]
    return ((sum((i+2+3*p)*v*v for i,v in enumerate(rest))+prod(v+1 for v in rest)+p)%13)-6
 def bank(b,x):return prod(raw(p,x) for p in G[b])
 def whole(views,other):
    return tuple(sum(views[c*d+z][b]*q**z for z in range(d)) for c in range(h) for b in range(m))+other
 literal=sum(prod(raw(p,x) for p in range(t)) for x in product(range(n),repeat=t))
 total_rank=total_shift=0
 for kinds in product(('L','H'),repeat=h*d):
    ranklist=[rank_terms(m,q,k) for k in kinds]
    shiftlist=[shift_terms(m,q,k) for k in kinds]
    # Build biclique-based bank projection for selected patterns; verify actual
    # row-constant omitted representative across every independent S axis.
    # All rank tuple products below independently use direct projection.
    if kinds.count('H') in (0,1,h*d):
      for b in range(m):
        bicliques=[]; incid=[]
        for slot, terms in enumerate(ranklist):
          edges={(ci,row(x,b)):x for ci,(_,c) in enumerate(terms) for x in c}
          incid.append(edges)
          N=defaultdict(list); J=defaultdict(list)
          for ci,j in edges:N[j].append(ci);J[ci].append(j)
          if slot%d==0: bicliques.append([(tuple(ss),(j,)) for j,ss in N.items()])
          else:bicliques.append([((ci,),tuple(jj)) for ci,jj in J.items()])
        # Verify exact projection after summing all biclique outputs.
        vals=defaultdict(int)
        for blocks in product(*bicliques):
          ss,jj=zip(*blocks)
          for cc in product(*ss):
            for rows in product(*jj):
              views=tuple(incid[k][(ci,j)] for k,(ci,j) in enumerate(zip(cc,rows)))
              # varying every bucket on one cycle while fixing all visible rows
              # changes at most the actual representative of that cycle
              for cyc in range(h):
                alt=list(cc)
                for k in range(cyc*d,(cyc+1)*d):alt[k]=ss[k][-1]
                views2=tuple(incid[k][(ci,j)] for k,(ci,j) in enumerate(zip(alt,rows)))
                x=whole(views,(0,)*(t-m*h));y=whole(views2,(0,)*(t-m*h))
                p=cyc*m+b
                assert x[:p]+x[p+1:]==y[:p]+y[p+1:]
                multi_omission_checks+=1
              for other in product(range(n),repeat=t-m*h):
                vals[cc,other]+=bank(b,whole(views,other))
        for cc in product(*(range(len(terms)) for terms in ranklist)):
          cs=[ranklist[k][ci][1] for k,ci in enumerate(cc)]
          for other in product(range(n),repeat=t-m*h):
            assert vals[cc,other]==sum(bank(b,whole(v,other)) for v in product(*cs))
            multi_projection_values+=1
    v1=v2=0
    for entries in product(*ranklist):
       sign=prod(a for a,c in entries);cc=[c for a,c in entries]
       for other in product(range(n),repeat=t-m*h):
          v1+=sign*prod(sum(bank(b,whole(v,other)) for v in product(*cc)) for b in range(m))
    for entries in product(*shiftlist):
       sign=prod(a for a,c in entries)
       for other in product(range(n),repeat=t-m*h):
          v2+=sign*prod(bank(b,whole(tuple(c[b] for a,c in entries),other)) for b in range(m))
    assert v1==v2
    total_rank+=v1;total_shift+=v2
    multi_contract_checks+=1
 assert total_rank==total_shift==literal

# Heterogeneous high words across many separate cycles; counts need not align.
multi_matching_cases=multi_free_positions=multi_mask_checks=0
for m,h in [(4,3),(5,5),(6,9),(7,12),(8,17),(5,605)]:
 t=m*h+1; d=33
 es=[[],[],[]]
 for c in range(h):
  for b in range(m):
   color=2 if m%2 and b==m-1 else b%2
   es[color].append((c*m+b,c*m+(b+1)%m))
 for trial in range(3):
  B=[[rng.randrange(2) for _ in range(m*h)] for _ in range(d)]
  O=[[((p//m)*m+(p%m+B[z][p])%m if p<m*h else p) for p in range(t)] for z in range(d)]
  def count(e):return sum(O[z][e[0]]==O[z][e[1]] for z in range(d))
  S=max(es,key=lambda e:sum(map(count,e)))
  weights=sorted((count(e),e) for e in S)[::-1]
  assert sum(w for w,e in weights)>Fraction(h*d,300)
  r=next(i for i,(w,e) in enumerate(weights,1) if i>h//600 and w>=Fraction(h*d,1200*i*i))
  pairs=[e for w,e in weights[:r]]
  used={p for e in pairs for p in e}; assert len(used)==2*r
  groups=pairs+[(p,) for p in range(t) if p not in used]
  owner={}
  for gi,g in enumerate(groups):
   got=0
   for z in range(d):
    if len(g)==2:
     if O[z][g[0]]!=O[z][g[1]]:continue
    elif g[0]<m*h:
     b=g[0]%m; col=2 if m%2 and b==m-1 else b%2
     if z%3!=col:continue
    key=(z,O[z][g[0]])
    assert key not in owner; owner[key]=gi; got+=1
    assert all(O[z][p]==key[1] for p in g)
   assert got>=Fraction(h*d,7200*r*r)
   multi_free_positions+=got
  for z in range(d):
   for c in range(h):
    for a,b in combinations(range(m),2):
     excluded={owner[key] for key in [(z,c*m+a),(z,c*m+b)] if key in owner}
     assert len(excluded)<len(groups)
     multi_mask_checks+=1
  multi_matching_cases+=1

assert 100**8*41**800 < 2**100*40**800
assert 2**23<3**16
C=2**30
def ceil_sqrt(x):
 s=isqrt(x)
 return s+(s*s<x)
def exp_t(t):return ceil_sqrt(C*C*t*t.bit_length()**2)
E=[0]+[exp_t(t) for t in range(1,5001)]
rate_checks=0
for t in range(16,5001):
 m=ceil_sqrt(t);h=t//m;s=(t+m-1)//m
 assert 4*h*h>=t
 assert E[t]-100>=5+h.bit_length()+4096*s*s.bit_length()
 for r in range(h//600+1,m*h//2+1):
  j=t-r
  # Avoid enormous powers; stronger sufficient integer bit length comparison.
  assert E[t]-E[j]-100 >= (7200*r*r*(4*m*h+1)).bit_length()
  rate_checks+=1
print(json.dumps(dict(biclique_edges=biclique_edges,coefficient_entries=coeff_count,complete_pattern_values=contract_checks,free_word_positions=free_words,incidence_edges=inc_count,mask_assignments=mask_checks,matching_cases=matching_cases,orbit_tuples=orbit_count,multi_projection_values=multi_projection_values,multi_pattern_values=multi_contract_checks,multi_omission_checks=multi_omission_checks,multi_matching_cases=multi_matching_cases,multi_free_positions=multi_free_positions,multi_mask_checks=multi_mask_checks,rate_checks=rate_checks),sort_keys=True,indent=2))
