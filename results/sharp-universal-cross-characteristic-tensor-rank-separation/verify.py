#!/usr/bin/env python3
"""Exact controls for type-orbit, residue phase lift and physical modular completion."""
import itertools as it
import math, json, random
from collections import Counter
from functools import reduce
from operator import and_, mul

def prod(xs): return reduce(mul, xs, 1)
def bc(xs): return reduce(and_, xs)
def indices(d,k): return it.product(range(d),repeat=k)
def typecase(k,d,b):
    letters=list(indices(d,k)); pos={u:i for i,u in enumerate(letters)}
    words=list(indices(d,b)); C=math.comb(b+d**k-1,d**k-1)
    def comp(total,n):
        if n==1: yield (total,); return
        for i in range(total+1):
            for tail in comp(total-i,n-1): yield (i,)+tail
    comps=list(comp(b,d**k)); assert len(comps)==C
    rank={g:i for i,g in enumerate(comps)}
    vals=[((11*i+5)%13)-6 for i in range(len(letters))]
    seen=Counter(); checks=0
    for w in it.product(words,repeat=k):
        g=[0]*len(letters); actual=1
        for u in zip(*w): g[pos[u]]+=1; actual*=vals[pos[u]]
        gt=tuple(g); block=rank[gt]
        assert comps[block]==gt and sum(gt)==b
        v=prod(x**e for x,e in zip(vals,gt))
        assert v==actual
        for q in (2,3,5,7): assert v%q==actual%q; checks+=1
        seen[gt]+=1; checks+=2
    for g in comps:
        count=math.factorial(b)//prod(math.factorial(x) for x in g)
        assert seen[g]==count; checks+=1
    return {'order':k,'d':d,'word_length':b,'types':C,'actual_type_entries':len(words)**k,'exact_checks':checks}

def masks(k,D,b,p,seed,compress=False):
    rng=random.Random(seed)
    base={u:rng.randrange(2) for u in indices(D,k)}
    base[(0,)*k]=0; base[(D-1,)*k]=1
    words=list(indices(D,b)); M=len(words); full=(1<<M)-1
    hterms=[]
    for t in range(b):
        for a in indices(D,k-1):
            v=[sum(1<<j for j,w in enumerate(words) if w[t]==ai) for ai in a]
            v.append(sum(1<<j for j,w in enumerate(words) if base[a+(w[t],)]))
            hterms.append(tuple(v))
    assert len(hterms)==b*D**(k-1)
    ones=(full,)*k
    hs={}; checks=0; raw_count=0; P=[]
    test_fields={2:[(3,2),(5,4),(7,6)],3:[(7,2),(13,3)],5:[(11,3),(31,2)]}[p]
    for q,z in test_fields: assert z!=1 and pow(z,p,q)==1
    for ix in indices(M,k):
        ws=[words[i] for i in ix]
        h=sum(base[u] for u in zip(*ws)); hs[ix]=h
        calc=sum(all(v>>i&1 for v,i in zip(f,ix)) for f in hterms)
        assert calc==h; checks+=1
        for q,z in test_fields:
            phase=prod(1+(z-1)*base[u] for u in zip(*ws))%q
            assert phase==pow(z,h,q)==sum(pow(z,c,q)*(h%p==c) for c in range(p))%q
            checks+=2
        if p==2:
            assert prod(1-2*base[u] for u in zip(*ws)) == 1-2*(h%2)
            checks+=1
    raw_terms=[]
    for c in range(p):
        rho=(-c)%p; e=hterms+[ones]*rho
        if compress:
            bank=Counter({ones:1})
            for f in it.product(e,repeat=p-1):
                g=tuple(bc(x) for x in zip(*f)); bank[g]+=p-1
            terms=[u for u,m in sorted(bank.items()) for _ in range(m%p)]
        else:
            terms=[ones]
            for f in it.product(e,repeat=p-1):
                g=tuple(bc(x) for x in zip(*f)); terms.extend([g]*(p-1))
        raw=1+(p-1)*len(e)**(p-1); raw_count+=raw
        assert len(terms)<=raw and (compress or len(terms)==raw)
        for ix,h in hs.items():
            expected=int(h%p==c)
            assert (1-pow((h-c)%p,p-1,p))%p==expected
            assert sum(all(v>>i&1 for v,i in zip(f,ix)) for f in terms)%p==expected
            checks+=2
        raw_terms.extend(tuple(x<<(c*M) for x in u) for u in terms)
        P.append(len(terms))
    n=p*M
    def Q(ix):
        cs=[i//M for i in ix]
        if len(set(cs))!=1:return 0
        return int(hs[tuple(i%M for i in ix)]%p==cs[0])
    return n,raw_terms,Q,{'order':k,'base':D,'word_length':b,'prime':p,'seed':seed,'raw_summands':raw_count,'actual_summands':len(raw_terms),'residue_summands':P,'physical_phase_entries':M**k,'phase_and_mask_checks':checks,'compressed_equal_terms':compress}

def completion(k,n,terms,Q,p,seed):
    r=len(terms); N=r+k*n; A=[]; new={}; cubes=0
    for l in range(k):
        own=set(range(r+l*n,r+(l+1)*n))
        rows=[1<<(r+l*n+i) for i in range(n)]
        for u,f in enumerate(terms):
            bits=f[l]
            while bits:
                x=bits&-bits; i=x.bit_length()-1; rows[i]|=1<<u; bits-=x
        for u in range(N):
            if u not in own:
                new[l,u]=len(rows); rows.append(1<<u)
        assert len(rows)==N; A.append(rows)
    def summand_count(ix): return bc([A[l][i] for l,i in enumerate(ix)]).bit_count()
    def physical(ix):
        if max(ix)<n:return Q(ix)
        count=summand_count(ix); assert count in (0,1); return count
    for ix in indices(n,k):
        assert physical(ix)==Q(ix)==summand_count(ix)%p;cubes+=1
    pivots=0; pentries=0; eliminations=0; sparsity=sum(x.bit_count() for rows in A for x in rows)
    for l in range(k):
        opp=[t for t in range(k) if t!=l]; tuples=set(); rebuilt=[0]*N
        for u in range(N):
            ix=[0]*k
            for t in opp:
                if r+t*n<=u<r+(t+1)*n:ix[t]=u-r-t*n
                else:ix[t]=new[t,u]
            key=tuple(ix[t] for t in opp)
            assert key not in tuples and max(key)>=n;tuples.add(key)
            assert bc([A[t][ix[t]] for t in opp])==1<<u
            pivots+=1
            for i in range(N):
                ix[l]=i; x=physical(tuple(ix)); assert x==((A[l][i]>>u)&1)
                rebuilt[i]|=x<<u;pentries+=1
        assert rebuilt==A[l]
        for i,row in enumerate(rebuilt):
            if i>=n: assert row.bit_count()==1; eliminations+=1; continue
            own=r+l*n+i; assert row>>own&1
            rem=row^(1<<own)
            while rem:
                bit=rem&-rem; u=bit.bit_length()-1
                assert rebuilt[new[l,u]]==bit; row-=bit; rem-=bit;eliminations+=1
            assert row==1<<own;eliminations+=1
    rng=random.Random(seed+991); trials=0; contractions=0
    if N**k<=250000:
        x=[[rng.randrange(p) for _ in range(N)] for _ in range(k)]
        brute=0
        for ix in indices(N,k):
            actual=physical(ix); assert actual in (0,1) and actual==summand_count(ix)%p
            brute+=actual*prod(x[l][i] for l,i in enumerate(ix));trials+=1
        encoded=[[sum(v for i,v in enumerate(x[l]) if A[l][i]>>u&1)%p for u in range(N)] for l in range(k)]
        assert brute%p==sum(prod(encoded[l][u] for l in range(k)) for u in range(N))%p
        contractions=1
    else:
        for _ in range(4000):
            ix=tuple(rng.randrange(N) for _ in range(k));actual=physical(ix)
            assert actual in (0,1) and actual==summand_count(ix)%p;trials+=1
    assert sparsity<=k*(n*r+N)
    return {'old_side':n,'completed_side':N,'actual_old_cube_entries':cubes,'actual_pivot_columns':pivots,'actual_pivot_entries':pentries,'unimodular_integer_row_controls':eliminations,'actual_completed_entries':trials,'complete_contractions':contractions,'factor_nonzeros':sparsity}

def main():
    types=[typecase(3,2,2),typecase(3,2,3),typecase(4,2,2),typecase(3,3,2)]
    records=[]
    for k,D,b,p,seed,compress in [(3,2,1,2,7,False),(3,2,2,2,19,False),(3,2,3,2,37,False),(4,2,1,2,29,False),(4,2,2,2,41,False),(3,2,1,3,61,False),(3,2,2,3,79,False),(3,2,1,5,83,True),(4,2,1,3,101,True)]:
        n,terms,Q,a=masks(k,D,b,p,seed,compress)
        a.update(completion(k,n,terms,Q,p,seed));records.append(a)
    out={'type_expansion':types,'phase_completion':records}
    out['totals']={key:sum(x[key] for x in records) for key in ['physical_phase_entries','phase_and_mask_checks','actual_old_cube_entries','actual_pivot_columns','actual_pivot_entries','unimodular_integer_row_controls','actual_completed_entries','complete_contractions']}
    out['totals']['type_exact_checks']=sum(x['exact_checks'] for x in types)
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__': main()
