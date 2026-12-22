"""Exact binary 3-dimensional quotient via heavy pairs; only rank-one dyads are admissible."""
from pathlib import Path
import itertools as it,json,collections as co
from fmm_a1354_large_core_binary_pair_fibers import data
from fmm_a1241_u5_one_external_direction import bitrank,reduce

def main():
 R=[]
 for idx in (3,12):
    A,h,a,b,L,G,N,gain,nr=data(idx)
    H=[z for z,r in gain.items()if r>=2];S=set(G);m=max(gain.values());k=len(L)+3-nr
    assert (m,k)==(2,9), (idx,m,k)
    P={tuple(sorted((x,y,x^y)))for x,y in it.combinations(H,2)}
    accepted=set();tested=set();hist=co.Counter();found=[]
    for I in sorted(P):
        wt=sum(gain.get(x,0)for x in I)
        C={z for x in I for z in H if z^x not in I}
        # If any of the four new classes is heavy we test its unique coset explicitly.
        occ={min(z^x for x in (0,*I)) for z in H if z not in I}
        # Otherwise all added gains are at most one; exact set intersections need ≥ k−wt ordinary hits.
        req=k-wt;assert req>=3
        if req==4:
            W=S & {x^I[0]for x in S}; W&={x^I[1]for x in W}
        elif req==3:
            # At least three present implies some representative with the chosen three offsets present.
            W=S&{x^I[0]for x in S};W&={x^I[1]for x in W}
        else:W=set()
        occ.update(min(z^x for x in (0,*I))for z in W if z not in I)
        for t in occ:
            if not t:continue
            F=tuple(sorted((*I,*(t^x for x in (0,*I)))))
            if F in tested:continue
            tested.add(F)
            if sum(gain.get(x,0)for x in F)<k:continue
            accepted.add(F)
            Z=[*N,*(v for x in F for v in G.get(x,()))];Q=bitrank(Z)
            hist[len(Q)]+=1
            if all(not reduce(x,Q)for x in L):found.append(dict(classes=F,rank=len(Q),columns=Z))
    print(idx,'heavy',len(H),'planes',len(P),'scanned',len(tested),'gain-passing',len(accepted),'rank counts',hist,'full',len(found),flush=True)
    R.append(dict(idx=idx,h=h,heavy=len(H),planes=len(P),scanned=len(tested),gain_passing=len(accepted),hist=hist,full=found))
 with Path('FMM-A1355-large-core-binary-pairspan-q3-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
