#!/usr/bin/env python3
"""Compact exact integer ordinary bounds by finite cross-packet substitution."""
from collections import Counter
import hashlib,json
from itertools import product
from math import prod
from pathlib import Path
from certify_macro_policy import all_words
R=Path(__file__).parent
AX=[(2,1,1),(1,2,1),(1,1,2)]
PRICE={(1,1,1):7,(1,1,2):14,(1,1,4):28,(1,1,8):56,
       (1,2,2):26,(1,2,4):52,(2,2,2):49}
def F(*L):return tuple(sorted(prod(T)for T in zip(*L)))
def baseline(P):
    K=[tuple(V for i,V in enumerate(AX)if i!=q)for q in P]
    return sum(PRICE[F(*W)]for W in product(*K))
def check(atlas,p):
    X=next(V for V in atlas if V['seed']==2 and tuple(V['centers'])==p)
    U=X['boxes'];W=[v for V in U for v in product(*V)]
    assert len(W)==len(set(W))==64 and set(W)==all_words(p)
    r=sum(PRICE[tuple(sorted(map(len,V)))]for V in U)
    assert r==X['lower_cost']
    return r
def opt(abc,atlas):
    fixed=r0=0
    parts=[]
    t3=(0,1,2);c3=check(atlas,t3)
    t0=(0,0,0);c0=check(atlas,t0)
    d=json.loads(abc.read_bytes())
    for S in d:
        opaque=[tuple((v,tuple(map(tuple,E))))for v,E in S['types']]
        mid={}
        exact=[(v,E)for v,E in opaque]
        for j,(v,E) in enumerate(exact):
            if v!=4 or len(E)!=3 or len({q for i,k,q in E})!=3:continue
            cnt=Counter(i for i,k,q in E)+Counter(k for i,k,q in E)
            q,=tuple(q for i,k,q in E if cnt[i]==cnt[k]==2)
            mid[q]=mid.get(q,0)+S['counts'][j]
        assert len(set(mid.values()))==1
        m=mid[0];r=S['source_rank'];n=S['source_size']
        M={(1,1,1):r-12*m}|{V:2*m for V in AX}
        A=sum(prod(M[V]for V in W)*PRICE[F(*W)]for W in product(M,repeat=3))
        saving=m**3*(6*(baseline(t3)-c3)+3*(baseline(t0)-c0))
        file=Path(S['source'])
        assert hashlib.sha256(file.read_bytes()).hexdigest()==S['sha256']
        print(json.dumps(dict(n=n,r=r,m=m,target=2*n**3,exact_integer_rank_upper=A-saving,
          endpoint_count=A,saving=saving,local_counts=[(t0,c0,baseline(t0)),(t3,c3,baseline(t3))],
          source_sha256=S['sha256']),sort_keys=True),flush=True)

if __name__=="__main__":
    W=json.loads((R/"catalog-finite-verified-templates.json").read_text())
    opt(R.parent/"p4-power/nonlaminar-two-moment.tapes.json",W)
