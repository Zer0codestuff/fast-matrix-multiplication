#!/usr/bin/env python3
"""Independent stdlib check of the signed evaluation DAGs, with no compiler or search."""
from replay import H,sh,P,P_POLISH
import json,gzip

def stage(X,I,O):
    assert X['inputs']==I and len(X['outputs'])==O
    S=[{}]+[{i:1}for i in range(I)]
    for p,a,b in X['gates']:
        assert 0<=a<len(S) and 0<=b<len(S) and p in ('+','-')
        D=S[a].copy();t=(1 if p=='+' else -1)
        for i,k in S[b].items():
            Nk=D.get(i,0)+t*k
            if Nk:D[i]=Nk
            else:D.pop(i,None)
        S.append(D)
    assert all(0<=j<len(S)for j in X['outputs'])
    return [S[j]for j in X['outputs']]

def check(path,expected):
    raw=path.read_bytes()
    assert sh(raw)==expected
    z=json.loads(gzip.decompress(raw));f=(H/z['source']).read_bytes()
    p=sh(f);assert p==z['source_sha'] and p in (P,P_POLISH)
    F=json.loads(gzip.decompress(f))['term_factors'];assert len(F)==336
    L=z['stages'];A,B,C=(stage(L['A'],64,336),stage(L['B'],64,336),stage(L['out'],336,64));Z=[{}for _ in range(336)]
    for i,X in enumerate(C):
        for j,v in X.items():Z[j][i]=v
    for X,Y in zip(zip(A,B,Z,strict=True),F,strict=True):
        W=1
        for a,b in zip(X,Y,strict=True):
            Q={j:u for j,u in enumerate(b)if u}
            if a==Q:continue
            if a!={j:-u for j,u in Q.items()}:raise ValueError("Wrong linear form")
            W=-W
        assert W==1
    counts=[len(L[k]['gates'])for k in ('A','B','out')]
    assert counts==z['add_sub_by_stage'] and sum(counts)==z['add_sub_total']
    return dict(file=path.name,sha=sh(raw),factor_source_sha=p,exact_terms=336,add_sub_by_leg=counts,add_sub_total=sum(counts))
if __name__=='__main__':
    paths={'executable-336-ZT.json.gz':'f686999aa538cdbfa0aae7ee8a89218b7d1d85d674766a2eed52bc8c196d9765',
        'executable-336-ZT-polish.json.gz':'67ccc92e645e465c500a3cb159b439aebb0ebe03e77292e0625d713fa5b9998e'}
    print(json.dumps([check(H/name,d)for name,d in paths.items()],indent=2))
