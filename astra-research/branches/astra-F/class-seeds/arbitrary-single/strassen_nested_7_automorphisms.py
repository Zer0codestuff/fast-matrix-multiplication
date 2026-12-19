#!/usr/bin/env python3
"""Certify a finite mode/term symmetry group of the standard nested Strassen seed."""
from strassen_nested_seed49 import *
from seed_removal_types import span_basis
from itertools import permutations
def make_map(points,targets,d):
    B={}
    for x,y in zip(points,targets,strict=True):
        while x:
           k=x.bit_length()-1
           if k not in B:B[k]=(x,y);break
           z,w=B[k];x^=z;y^=w
        if not x and y:return None
    if len(B)!=d or len(system_cols(w for z,w in B.values()))!=d:return None
    U=[]
    for j in range(d):
        x=1<<j;y=0
        while x:
            z,w=B[x.bit_length()-1];x^=z;y^=w
        U.append(y)
    assert all(xor_words(U[j] for j in bits(x))==y for x,y in zip(points,targets))
    return U
def compose(p,q):return tuple(q[j] for j in p)
def finite_closure(G,n):
    s=tuple(range(n));K={s};Q=[s]
    for f in Q:
      for g in G:
        p=compose(f,g)
        if p not in K:K.add(p);Q.append(p)
    return K
if __name__=='__main__':
    FF=[tuple(bitcode(x) for x in t) for t in F0];U=[tuple(t[m] for t in FF) for m in range(3)]
    AA=[span_basis(x) for x in U]
    S=[tuple(map(int,l.split())) for l in (H/'strassen_nested_seed49_5081_7.in').read_text().splitlines()[1:]]
    L={t:i for i,t in enumerate(S)}
    idx={}
    for i,j in product(range(7),repeat=2):
        t=tuple(bitcode(kron(a,b)) for a,b in zip(F0[i],F0[j]))
        idx[i,j]=L[t]
    assert len(set(idx.values()))==49
    R={}
    for p in permutations(range(7)):
        route=[tuple(sorted(sum(1<<p[j] for j in bits(x)) for x in v)) for v in AA]
        for m in permutations(range(3)):
            if not all(route[k]==AA[m[k]] for k in range(3)):continue
            R.setdefault(m,[]).append(p)
    C={}
    for m,L in R.items():
      for p,q in product(L,repeat=2):
       for toggle in (False,True):
        D=[None]*49
        for i,j in product(range(7),repeat=2):D[idx[i,j]]=idx[(q[j],p[i]) if toggle else (p[i],q[j])]
        D=tuple(D);assert sorted(D)==list(range(49))
        if D in C:continue
        X=[make_map([t[k] for t in S],[S[D[i]][m[k]] for i in range(49)],16) for k in range(3)]
        assert all(X)
        C[D]={'terms':D,'modes':m,'maps':X}
    G=[];Z=finite_closure(G,49)
    for p in sorted(C):
        if p not in Z:
            G.append(p);Z=finite_closure(G,49)
    assert Z==set(C)
    shape0=(16,16,16)
    assert xor_words(rank1(*x,shape0) for x in S)==goal
    print({str(m):len(p) for m,p in R.items()},'term group',len(C),'generators',len(G),flush=True)
    (H/'strassen_nested_7_automorphisms.json').write_text(json.dumps({'order':len(C),'generators':[C[p] for p in G]},separators=(',',':'))+chr(10))
