"""Audit all weighted queries and simulate the weighted decoder over Z/6."""
import json,itertools
from collections import defaultdict,Counter
from math import gcd
from verify import D, U, V, W, states, sign_normal, bezout, get
src=json.loads((D/'shared4.json').read_text());cert=json.loads((D/'budget.json').read_text())
n=len(states);ids={w:[] for w in states}
for j,w in enumerate(W):ids[sign_normal(w)].append(j)
mass=[len(ids[w]) for w in states]+[0]*4
def inspect(c):
    a,b=c['h']; reuse=dict(c['reused']);rs=c['residual']
    assert len(reuse)==len(c['reused']) and all(0<=idx<313 and d!=0 for idx,d in reuse.items())
    # Expand all 3087 bilinear coefficients; never assume a rank drop from counts.
    for i,k in itertools.product(range(49),range(63)):
        u,v=divmod(i,7);x,y=divmod(k,9)
        assert ((a[u]*b[y]) if v==x else 0)==sum(U[j][i]*V[j][k]*q for j,q in reuse.items())+sum(a[u]*z[v]*zz[x]*b[y] for z,zz in rs)
    sig=[]
    for w in states:
        off={next(x for x in W[j] if x)*reuse.get(j,0) for j in ids[w]}
        assert len(off)==1
        sig.append(sum(a[z%7]*b[z//7]*ww for z,ww in enumerate(w))-next(iter(off)))
    return sig+[0]*4,len(rs)
H,cols=get('shared4.json');r0,c0=inspect(dict(h=H[0],**src['shared']))
for j in range(n):cols[j][0]=r0[j]
basis=[bezout(c) for c in cols];P=[];cost=[]
for q in cert['pool']:
    if 'shared' in q:r,c=inspect(q['shared'])
    else:
        a,b=q['probe'];assert 0<a<128 and 0<b<512
        r=[sum(w for z,w in enumerate(row) if (a>>(z%7))&1 and (b>>(z//7))&1) for row in states]+[0]*4;c=7
    P.append(r);cost.append(c)
seen={};hist=Counter()
for p in src['exceptional_primes']:
    inv=[pow(next(v for v in c if v%p),-1,p) for c in cols]
    buckets=defaultdict(list)
    for i,c in enumerate(cols):buckets[tuple(inv[i]*v%p for v in c)].append(i)
    groups=cert['trees'][str(p)]
    expected={tuple(v) for v in buckets.values() if len(v)>1}
    assert expected=={tuple(ent['group']) for ent in groups} and len(expected)==len(groups)
    for ent in groups:
        def audit(tr,g):
            if 'replay' in tr:
                assert sorted(tr['replay'])==sorted(g)
                ms=[mass[i] for i in g]
                return (sum(ms)-(max(ms) if min(ms)>0 else 0)) if len(g)>1 else 0
            j=tr['query'];parts=defaultdict(list)
            for i in g:parts[P[j][i]*inv[i]%p].append(i)
            assert set(tr['branches'])==set(map(str,parts))
            return cost[j]+max(audit(tr['branches'][str(y)],gg) for y,gg in parts.items())
        c=audit(ent['tree'],ent['group']);assert c==ent['cost'];hist[c]+=1
        seen[p,tuple(ent['group'])]=ent['tree']
assert sorted(hist.items())==[tuple(x) for x in cert['cost_histogram']]
assert max(hist)==cert['tail_cost_max']
# Physical input fault simulation. Z/6 elements generate cyclic groups of order
# 2,3,6. Map each observed syndrome to the known test prime to pick a certified
# tree; arbitrary-ring implementations may instead search the finite query pool.
Q=6;nt=0;worst=0
physical=[states.index(sign_normal(w)) for w in W]+[n]*c0+[n+1]*7+[n+2]*7+[n+3]*7
for raw_idx,true in enumerate(physical):
    for e0 in range(1,6):
        sign=next(x for x in W[raw_idx] if x) if raw_idx<313 else 1
        e=e0*sign%Q;syn=[x*e%Q for x in cols[true]]
        divisor=gcd(6,*syn);mod=6//divisor;prime=2 if mod%2==0 else 3
        s=[(x//divisor)%prime for x in syn];j=next(x for x in s if x);key=tuple(x*pow(j,-1,prime)%prime for x in s)
        sc=[pow(next(x for x in c if x%prime),-1,prime) for c in cols]
        class_ids=tuple(i for i,c in enumerate(cols) if tuple(v*sc[i]%prime for v in c)==key)
        actual={i:sum(x*y for x,y in zip(basis[i],syn))%Q for i in class_ids}
        actual={i:v for i,v in actual.items() if all(z*v%Q==x for z,x in zip(cols[i],syn))}
        assert true in actual
        tr=seen[prime,class_ids] if len(class_ids)>1 else {'replay':list(class_ids)};spent=0
        while 'query' in tr:
            q=tr['query'];measured=P[q][true]*e%Q;spent+=cost[q]
            actual={i:v for i,v in actual.items() if P[q][i]*v%Q==measured}
            # Prime-normalized oracle branch below uses the observed nonzero
            # syndrome component, not the identity of the corrupt multiplication.
            y=(measured//divisor)*pow(j,-1,prime)%prime;tr=tr['branches'][str(y)]
        remain=set(actual)&set(tr['replay'])
        if len(remain)>1:
            candidates=sorted((i for i in remain if i<n),key=lambda i:(mass[i],i))
            if all(i<n for i in remain):candidates=candidates[:-1]
            for cand in candidates:
                for pos in ids[states[cand]]:
                    spent+=1
                    if pos==raw_idx:break
                else:remain.remove(cand);continue
                remain={cand};break
        assert remain=={true};nt+=1;worst=max(worst,spent)
assert worst<=max(hist)
print(json.dumps(dict(prefix_products=313+c0+21,upper_tail=max(hist),total_upper=313+c0+21+max(hist),verified_auxiliary_identities=1+sum('shared' in q for q in cert['pool']),faults_exercised_mod6=nt,maximum_tail_in_exercised_cases=worst,query_cost_histogram=dict(Counter(cost))),indent=2))
