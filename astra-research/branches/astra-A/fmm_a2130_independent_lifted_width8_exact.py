#!/usr/bin/env python3
'''Independent ordered replay, physical rank invariants, and anchor differences.'''
from pathlib import Path
from itertools import product,permutations
from collections import Counter
from fractions import Fraction
import hashlib,json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2104_quad_five_singleton_exact import rank


def rankQ(row):
    p={}
    for i in range(6):
        x={k:Fraction(row[6*i+k])for k in range(6)if row[6*i+k]}
        while x:
            h=max(x);x0=x[h]
            if h not in p:p[h]=[(j,c/x0)for j,c in x.items()];break
            for j,c in p[h]:
                k=x.get(j,0)-c*x0
                if k:x[j]=k
                else:x.pop(j,None)
    return len(p)

def can(G):
    V=[tuple(rankQ(x)for x in t)for t in G]
    return min(tuple(sorted(tuple(x[i]for i in k)for x in V))for k in permutations(range(3)))

def replay(F):
    C=[0]*(36**3)
    for t in F:
        A,B,W=[[(i,x)for i,x in enumerate(v)if x]for v in t];
        for (i,u),(j,v),(k,w) in product(A,B,W):C[1296*i+36*j+k]+=(u*v)*w
    for i,j,k in product(range(36),repeat=3):
        expect=int(i%6==j//6 and j%6==k//6 and k%6==i//6)
        assert C[1296*i+36*j+k]==expect
    return len(C)

def main():
    K=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));A=list(load());F=list(tuple(enc(v))for v in A[0][1]);Maps=[]
    for h in range(3):
      H={}
      for p,G in enumerate(K['packets']):
       V={0}
       for i in K['bases'][p][h][0]:
        v=F[G[i]][h];V|={x^v for x in V}
       for x in V-{0}:assert x not in H;H[x]=p
      Maps.append(H)
    def crossing(B):
        U=[]
        for t in B:
            P=[M.get(v,-1)for M,v in zip(Maps,t)]
            if P[0]<0 or len(set(P))>1:U.append(t)
        return [len(U),tuple(rank([t[h]for t in U])for h in range(3))]
    if len(A)<5:raise ValueError('missing references')
    Base={p:can([[[int(x.get(k,0))for k in range(36)]for x in t]for t in G])for p,G in A};B={p:set(tuple(enc(x))for x in G)for p,G in A};
    cores={p:crossing(T)for p,T in B.items()}
    print('baseline crossing',[(p[:10],g)for p,g in cores.items()])
    O=[];sig=set()
    for p in sorted(Path('.').glob('FMM-A2129-GL-width8-lift-result-*-TERNARY-EXACT-0.json')):
        Z=json.load(p.open());G=list(zip(*(Z[h]for h in 'uvw')));assert len(G)==153 and all(abs(x)<=1 for t in G for r in t for x in r)
        k=replay(G);J=can(G);sig.add(J)
        T=set(tuple(sum((x&1)<<i for i,x in enumerate(r))for r in t)for t in G);assert len(T)==153
        W=dict(path=p.name,sha=hashlib.sha256(p.read_bytes()).hexdigest(),coefficients=k,base_gauges=[p for p,L in Base.items()if L==J],crossing=crossing(T),overlap=sorted([(p,len(L&T))for p,L in B.items()],key=lambda x:-x[1]));O.append(W);print(W,flush=True)
    print('distinct signatures among 6',len(sig),flush=True)
    Path('FMM-A2130-regauged-width8-153-independent-result.json').write_text(json.dumps(dict(verified=O,rank_invariants=len(sig),reference_crossings=cores),indent=2)+'\n')
if __name__=='__main__':main()
