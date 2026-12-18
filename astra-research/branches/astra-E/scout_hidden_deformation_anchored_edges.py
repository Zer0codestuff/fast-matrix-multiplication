"""Numerical-size exact exploratory hidden curves on ordinary/fixed edge packets."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,combinations
from random import Random
from time import perf_counter
from pathlib import Path
import json
from edge_pair_abstract import abstract
from rankone_slice_locus_packets import kernel
from instantiate_symbolic_sparse import setup,coordinates,form,native
from merge_weighted_pairs_exact import normalize,norm
HERE=Path(__file__).resolve().parent

def run(d):
    t0=perf_counter();f,dead,delta,new=setup(d,'a2-final2');R=coordinates(d,delta);ri=[{v:i for i,v in enumerate(r)} for r in R];out=[];rng=Random(62593)
    def pair(src,a,b,j):
        T=('edge',(a,b),src);w,g=form(f,T,j,R,delta);X=native(ri,{k:k for k in range(6,d)},j,g)[1:];return {i:w*q for i,q in zip(X[::2],X[1::2])}
    def virt(A,x):
        j,D=A[1];r=[v.copy() for v in A[0]]
        for k,b in D.items():r[j][k]=r[j].get(k,0)+x*b
        return [{k:y for k,y in z.items() if y} for z in r]
    def evaluation(F,x):
        return sum(x.get(k,0)*v for k,v in F.items())
    B=abstract()
    for a in range(6):
        E=[[pair(i%12,*(q if i<12 else tuple(reversed(q))),j) for j in range(3)] for i in range(24) for q in [(a,6)]]
        H={i for i in range(24) if ('edge',((a,6) if i<12 else (6,a)),i%12) in dead}
        active={i for i in range(24) if i not in H and all(E[i])};unexplained=[i for i in H if all(E[i])]
        candidates={}
        for i in range(24):
            rr,kk=divmod(i%12,3)
            if rr not in (1,3):continue
            j=(-kk)%3;s0=(12 if i<12 else 0)+3+(1-j)%3
            W={k:v*(1 if rr==1 else -1) for k,v in E[s0][j].items()}
            candidates[i]=(j,W)
        coeff=[0,0,0]
        for j in range(3):
            U=kernel([[v[j][q] for w,v in B] for q in range(13)],24);D=set().union(*(E[i][j].keys() for i in range(24)))
            coeff[j]=sum(any(sum(u*E[i][j].get(k,0) for i,u in enumerate(q) if u) for k in D) for q in U)
        deriv=None
        if not any(coeff) and not unexplained:deriv='exact by abstract map'
        else:
            ss=[]
            for _ in range(8):
                V=[{u:rng.randrange(-3,4) for u in range(len(R[j])*len(R[(j+1)%3]))} for j in range(3)];ar=0
                for i,(j,W) in candidates.items():
                    if i in unexplained:continue
                    p=evaluation(W,V[j]);a0,b0=(j+1)%3,(j+2)%3
                    ar+=p*evaluation(E[i][a0],V[a0])*evaluation(E[i][b0],V[b0])
                ss.append(ar)
            deriv='sample zero only' if not any(ss) else 'not an identity'
        drops=[]
        if deriv!='not an identity':
            P0={F(x) for x in range(-4,5) if x}
            for i,(j,W) in candidates.items():
                F0=E[i][j]
                if W:
                    q=next(iter(W));h=-F0.get(q,0)/W[q]
                    if h:P0.add(h)
            for x in sorted(P0):
                G=[];merged=Counter()
                for i in range(24):
                    if i in unexplained:continue
                    V=virt((E[i],candidates.get(i,(0,{}))),x)
                    if not all(V):continue
                    G.append(i);V=[normalize(t)[1] for t in V]
                    V=[norm(t)[0] for t in V]
                    for j in range(3):merged[j,V[(j+1)%3],V[(j+2)%3]]+=1
                n=len(G);best=n-max((sum(v-1 for k,v in merged.items() if k[0]==j) for j in range(3)),default=0)
                if best<len(active):drops.append(dict(parameter=str(x),survive=n,after_merge=best,net=len(active)-best))
        row=dict(anchor=a,base_active=len(active),omitted_not_zero=unexplained,failed_factor_relations=coeff,derivative=deriv,positive_proposals=drops);out.append(row)
        print(row,'seconds',round(perf_counter()-t0,1),flush=True)
        (HERE/f'd{d}-hidden-anchored-edge-scout.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run(int(__import__('sys').argv[1]))
