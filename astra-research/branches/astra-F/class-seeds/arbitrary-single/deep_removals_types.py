#!/usr/bin/env python3
"""Canonical exact relation-code types via incidence color refinement."""
from seed_removal_types import *
from math import factorial,prod
def one(D,n,return_p=False):
    # Coupled color refinement on term, mode and nonzero relation vertices.
    V=[[] for i in range(n+3)]
    def edge(i,j):
        V[i].append(j);V[j].append(i)
    for m,R in enumerate(D):
        for r in R:
            if not r:continue
            j=len(V);V.append([]);edge(n+m,j)
            for i in bits(r):edge(i,j)
    c=[0]*n+[1]*3+[2]*(len(V)-n-3)
    while True:
        t=[(c[i],tuple(sorted(c[j] for j in v))) for i,v in enumerate(V)]
        d={t:i for i,t in enumerate(sorted(set(t)))}
        q=[d[v] for v in t]
        if len(set(q))==len(set(c)):break
        c=q
    E=defaultdict(list)
    for i,c in enumerate(q[:n]):E[c].append(i)
    O=[E[c] for c in sorted(E)]
    tries=prod(factorial(len(t)) for t in O)
    best=None
    for A in product(*(permutations(t) for t in O)):
        p=sum(A,())
        f=tuple(sorted(tuple(sorted(sum(((r>>j)&1)<<i for i,j in enumerate(p)) for r in v)) for v in D))
        if best is None or f<best:best=f;perm=p
    return (best,tries,perm) if return_p else (best,tries)
def main(n,name):
    S=read(name)
    source=H/f'deep_removals_{name}_n{n}_postcodim1_masks.txt'
    A0={};counts=Counter()
    for line in source.read_text().splitlines():
        p,*r=map(int,line.split());J=tuple(bits(p));assert len(J)==n
        D=tuple(sorted(span_basis([S[i][m] for i in J]) for m in range(3)))
        assert sorted(n-(len(x).bit_length()-1) for x in D)==sorted(r)
        k,t=one(D,n);counts['canon_checks']+=t
        if k not in A0:A0[k]={'rank_type':[n-(len(x).bit_length()-1) for x in k],'relations':k,'terms':coord(k,n),'witness':(name,J),'masks':[]}
        A0[k]['masks'].append(p)
        counts['subsets']+=1
    V=[A0[k] for k in sorted(A0)]
    P=H/f'deep_removals_types_{name}_n{n}.json'
    P.write_text(json.dumps(V,separators=(',',':'))+'\n')
    print(name,n,'types',len(V),'counts',dict(counts),'rank types',dict(Counter(tuple(x['rank_type']) for x in V)),flush=True)
if __name__=='__main__':main(int(sys.argv[1]),sys.argv[2] if len(sys.argv)>2 else 'AT47')
