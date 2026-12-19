#!/usr/bin/env python3
"""All small-subspace substitution cardinal constraints on the 6-cube rank-10 case."""
from pair49_shrink import *
from math import comb
from itertools import product,combinations

def subspaces(d):
    ans=set()
    for B in combinations(range(1,64),d):
        U={0}
        for v in B:
            if v in U:break
            U|={v^w for w in U}
        else:ans.add(sum(1<<j for j in U))
    return sorted(ans)

def quotient(U):
    P=system_cols(U);J=sorted(P,reverse=True);F=[j for j in range(6) if j not in P]
    def proj(v):
        for h in J:
            if v>>h&1:v^=P[h]
        return sum(((v>>h)&1)<<i for i,h in enumerate(F))
    return proj,len(F)

def koszul(S,m,U):
    a,b=(m+1)%3,(m+2)%3
    g,n=quotient(U)
    E={}
    for t in S:
        A=g(t[m]);B=t[a];C=t[b]
        for j in bits(B):
            for h in bits(A):E[j,h]=E.get((j,h),0)^C
    rank=0
    for p in range(n):
        P=[sum(1<<j for j in c) for c in combinations(range(n),p)]
        Q={sum(1<<j for j in c):i for i,c in enumerate(combinations(range(n),p+1))}
        v=len(system_cols(xor_words(E.get((j,h),0)<<(6*Q[u|(1<<h)]) for h in range(n) if not u>>h&1)
                           for u in P for j in range(6)))
        d=comb(n-1,p);rank=max(rank,(v+d-1)//d)
    return rank

if __name__=='__main__':
    A=json.loads((H/'pair49_deep_removals_classified_n11.json').read_text())
    i=next(i for i,t in enumerate(A) if t['rank_type']==[6,6,6]);S=A[i]['terms']
    Z=json.loads((H/'pair49_deep_n11_substitution_koszul.json').read_text())
    spaces={d:subspaces(d) for d in (2,3,4,5)}
    print('spaces',[(d,len(L)) for d,L in spaces.items()],flush=True)
    out=[]
    for m in range(3):
        F={}
        bad=sum(1<<u for u in Z['modes'][m]['bad_directions'])
        for d,L in spaces.items():
            T=Counter();new=0
            for M in L:
                W=M&bad
                if W.bit_count()<=max(0,10-min(6*6,2**(6-d)*6)):continue
                q=10-koszul(S,m,tuple(bits(M)));T[q]+=1
                if q>=W.bit_count():continue
                if q<F.get(W,100):F[W]=q;new+=1
            print(m,d,'new',new,dict(T),flush=True)
        out.append({'mode':m,'constraints':sorted(F.items())})
    (H/'pair49_deep_n11_subspace_cuts.json').write_text(json.dumps({'type':i,'modes':out},separators=(',',':'))+chr(10))
