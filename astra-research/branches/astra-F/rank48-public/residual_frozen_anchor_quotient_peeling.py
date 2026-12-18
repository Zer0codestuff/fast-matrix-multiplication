#!/usr/bin/env python3
"""Exact rank-additivity certificates for subsets of released frozen terms, over F2."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json,sys
D=Path(__file__).resolve().parent
def rank(V):
    P={}
    for v in V:
        while v:
            k=v.bit_length()-1
            if k not in P:P[k]=v;break
            v^=P[k]
    return len(P)
def reduction(F,E,R):
    v=[int(x) for x in F]
    a=[sum(x*y for x,y in zip(row,v)) for row in R]
    return tuple(x-sum(y*z for y,z in zip(row,a)) for x,row in zip(v,E))
def main(name,maxs=6):
    X=json.loads((D/(name+'_residual_8cube.json')).read_text())
    F=X['frozen_tensor_factorization'];ids=X['frozen_ids']
    U=[tuple(reduction(f,E,R) for f,E,R in zip(t,X['ambient_integer_embeddings'],X['ambient_integer_retractions'])) for t in F]
    br=lambda a:sum((x&1)<<j for j,x in enumerate(a))
    Q=[tuple(br(f) for f in t) for t in U]
    V=[sorted(set(q[m] for q in Q)) for m in range(3)]
    assert all(len(s)==rank(s)==8 for s in V)
    M=[{p:i for i,p in enumerate(v)} for v in V]
    E=[tuple(M[m][t] for m,t in enumerate(q)) for q in Q]
    assert len(set(E))==32
    assert all(len({(q[i],q[j]) for q in E})==32 for i,j in combinations(range(3),2))
    def peel_c(S):
        s=list(S);moves=[]
        while s:
            C=[Counter(E[i][m] for i in s) for m in range(3)]
            p=next((i for i in s if sum(C[m][E[i][m]]==1 for m in range(3))>=2),None)
            if p is None:break
            M=[m for m in range(3) if C[m][E[p][m]]==1]
            moves.append((p,M[:2]));s.remove(p)
        return s,moves
    rec=[]
    for k in range(1,maxs+1):
        pool=Counter();examples=[];hard=[]
        for S in combinations(range(32),k):
            L,W=peel_c(S);pool[len(L)]+=1
            if len(L)==k:
                hard.append([ids[i] for i in L])
                if len(examples)<6:examples.append(([ids[i] for i in L],[E[i] for i in L]))
        print('released anchors',k,'terminal core sizes',dict(pool),'examples',examples,flush=True)
        rec.append({'released':k,'counts_terminal_core_sizes':pool,'examples_minimal_nonpeel':examples,'fully_unpeeled_subsets':hard})
    out={'frozen_ids':ids,'quotient_primitive_basis_masks_mod2':V,'label_triples':E,'checked':rec}
    (D/(name+'_frozen_anchor_peeling_upto'+str(maxs)+'.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',int(sys.argv[2]) if len(sys.argv)>2 else 5)
