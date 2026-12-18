#!/usr/bin/env python3
"""Termwise constants and isotopy-invariant disjoint nonintegrality edges on a rational curve."""
from residual_curve_local_surgery import *
from fractional_term_graph import cycle_trace
def main(name,path):
    D0,T,V=load(name)
    R=json.loads(path.read_text())
    C=[(list(map(F,a)),list(map(F,b))) for a,b in R['pade']]
    Z=normalize_data(C);fixed=[]
    for i,row in enumerate(Z):
        if any(len(x)>1 for h,_,_ in row for x in h):continue
        A=one;B=one
        for _,g,b in row:A=polyprod(A,g);B=polyprod(B,b)
        assert B!=zero
        assert B[0]
        if A==[x*A[0]/B[0] for x in B]:fixed.append(i)
    fixed0={D0['residual_ids'][i] for i in fixed};I=set(D0['frozen_ids'])|fixed0
    M=json.loads((D/(name+'_fractionality_graph.json')).read_text())
    E=[r for r in M['edge_certificates'] if set(r['term_ids'])<=I]
    pairs=[]
    for r in E:
        a,b=r['term_ids']
        if (a in fixed0)!=(b in fixed0):pairs.append((a,b,r) if a in fixed0 else (b,a,r))
    G=defaultdict(list)
    for a,b,r in pairs:G[a].append((b,r))
    best=[]
    def find(K,H,V):
        nonlocal best
        if not K:
            if len(H)>len(best):best=H
            return
        a,*K=K;find(K,H,V)
        for b,r in G[a]:
            if b not in V:find(K,H+[r],V|{b})
    find(sorted(fixed0),[],set())
    print(path.name,'fixed residual indices',fixed,'full ambient',sorted(fixed0),'pair matching',[(v['term_ids'],v['value']) for v in best],flush=True)
    (path.with_name(path.stem+'_constant_terms.json')).write_text(json.dumps({'unchanged_residual_term_indices':fixed,'unchanged_ambient_term_indices':sorted(fixed0),'disjoint_universal_fractional_witnesses':best},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1],Path(sys.argv[2]))
