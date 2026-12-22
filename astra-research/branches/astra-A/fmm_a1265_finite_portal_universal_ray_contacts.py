"""Rigorous supergraph of every possible finite common ray in the twelve selectors."""
import collections as co,itertools as it,math,gzip,json
from pathlib import Path
from fractions import Fraction as Q
import fmm_a1263_exact_tuple_portal_pivots as p
def noncollinear(A,B,mode,ua,ub):
    onlya=ua-B.keys();onlyb=ub-A.keys()
    if onlya and ub:
        return (min(onlya),min(ub))
    if onlyb and ua:
        return (min(ua),min(onlyb))
    for k,l in it.combinations(A.keys()|B.keys(),2):
        X=p.sub(p.mul(A.get(k,{}),B.get(l,{})),p.mul(A.get(l,{}),B.get(k,{})))
        if X and p.unit(X,mode):return (k,l)
def possible(F,mode,h):
    D=[p.normalize(W[h],mode)[0]for W in F]
    U=[{k for k,P in V.items()if p.unit(P,mode)}for V in D]
    K=[];H=[]
    for i,j in it.combinations(range(153),2):
        A,B=D[i],D[j];z=noncollinear(A,B,mode,U[i],U[j])
        if z is None:H.append((i,j))
        else:K.append((i,j,*z))
    C=co.defaultdict(set)
    for i,j in H:C[i].add(j);C[j].add(i)
    V=set(range(153));L=[]
    while V:
        K0={min(V)};Q0=list(K0)
        while Q0:
            i=Q0.pop()
            for j in C[i]-K0:K0.add(j);Q0.append(j)
        V-=K0;L.append(sorted(K0))
    assert len(K)+len(H)==153*152//2
    print(mode,h,'potential contacts',len(H),'non-single components',co.Counter(len(X)for X in L if len(X)>1),'grid width',sum(len(X)**2 for X in L),flush=True)
    return dict(possible=H,classes=L,excluded=K)
def main():
    H=[]
    for mode,c in [('zero',0),('one',1),('ord',None)]:
        F=p.local(c)
        for h in range(3):H.append(dict(mode=mode,axis=h,data=possible(F,mode,h)))
    with gzip.open('FMM-A1265-portal12-ray-contact-supergraphs.json.gz','xt')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
