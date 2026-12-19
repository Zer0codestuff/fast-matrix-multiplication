#!/usr/bin/env python3
"""Verify rank-additive 4^3 blocks using exact codimension <=2 rank-one-span replay.
Uses Buczynski, Postinghel & Rupniewski, arXiv:1902.06582, Theorem 4.17
(concise summand with rank at most its first marginal dimension plus two;
valid over arbitrary base fields)."""
from pair49_shrink import *

def add(E,x):
    while x:
        i=x.bit_length()-1
        if i not in E:E[i]=x;return True
        x^=E[i]
    return False

def mod(E,x):
    for i in sorted(E,reverse=True):
        if x>>i&1:x^=E[i]
    return x

def flatten(T,S):
    a,b,c=S
    return [xor_words(sum(y<<(j*c) for j in bits(x)) for z,x,y in T if z>>i&1) for i in range(a)]

def quotient_replay(T,r):
    """For a concise 4-cube, all <=r-dimensional rank-one extensions in one mode."""
    W=flatten(T,(4,4,4)); E={}
    for x in W:assert add(E,x)
    Q=defaultdict(list)
    for x,y in product(range(1,16),repeat=2):
        z=sum(y<<(4*j) for j in bits(x));Q[mod(E,z)].append(z)
    L=sorted(k for k in Q if k)
    G={(0,)}
    if r>=5:G.update((0,h) for h in L)
    if r>=6:G.update((0,*sorted((h,k,h^k))) for h,k in combinations(L,2))
    assert r in (4,5,6)
    N=Counter();witness=None
    for V in G:
        B={}
        for h in V:
            for z in Q.get(h,()):add(B,z)
        N[len(V),len(B)]+=1
        if not any(mod(B,z) for z in W):witness=V;break
    return {'cap':r,'candidate_subspaces':len(G),'tested':sum(N.values()),'hist':[(k,n) for k,n in sorted(N.items())],'contains_target':witness}

def run():
    D=json.loads((H/'pair49_deep_removals_classified_n13_nested7.json').read_text())
    B=json.loads((H/'strassen_nested_7_n13_blocks.json').read_text());found=[]
    for rec in B:
        i=rec['type'];d=D[i];R=d['rank_type'];assert R==[8]*3
        b=rec['blocks'];assert len(b)==2
        for m in range(3):assert len(system_cols(x for u in b for x in u['embedding'][m]))==8
        T=[];V=[]
        for j,u in enumerate(b):
            X=u['terms'];K=u['shape'];assert K==[4]*3
            for m in range(3):assert len(system_cols(flatten([tuple(x[(m+k)%3] for k in range(3)) for x in X],K)))==4
            p=7-j;assert len(X)==p
            g=quotient_replay(X,p-1);assert g['contains_target'] is None
            g['rank']=p;V.append(g)
            T.extend(tuple(xor_words(w[k] for k in bits(v)) for w,v in zip(u['embedding'],t)) for t in X)
        assert xor_words(rank1(*t,R) for t in T)==xor_words(rank1(*t,R) for t in d['terms'])
        assert len(T)==13
        found.append({'type':i,'masks':len(d['masks']),'rank':13,'proof_by_blocks':V})
    p=H/'strassen_nested_7_n13_additivity.json'
    p.write_text(json.dumps({'theorem':'Buczynski-Postinghel-Rupniewski Thm 4.17 (all fields)', 'source':'https://arxiv.org/abs/1902.06582','types':found},separators=(',',':'))+chr(10));print(found)
if __name__=='__main__':run()
