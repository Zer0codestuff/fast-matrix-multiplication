#!/usr/bin/env python3
"""Prolong all relaxed pair constraints via monomial components without floating point."""
import json,sys
from itertools import product,combinations_with_replacement
from collections import Counter
from F689_borel_pair_census import constraints,P
from F690_borel_triple_census import ambient,paths

def rca(t,p):
    return [dict(((a,t*(c//t)+(t-1-c%t)),co) for (a,c),co in v.items()) for v in constraints(t,p)]
def rba(t,p):
    return [dict(((2*(1-a%2)+(1-a//2),(1-b//t)*t+b%t),co) for (a,b),co in v.items()) for v in constraints(t,p)]
def rbc(t,path,amb,es):
    ans=[]
    for j,k in product(range(2),repeat=2):
        slot=(1-j)*2+k; desc=amb[path[slot]]
        ans.extend({(j*t+x,k*t+y):1} for x,y in es if (x,y) not in desc['S'])
        ans.extend({(j*t+x,k*t+x):co for x,co in v.items()} for v in desc['high'])
    return ans
def quotient(t,pro,deg):
    dims=(4,2*t,2*t)
    b=[list(combinations_with_replacement(range(d),r)) for d,r in zip(dims,deg)]
    inds=[{v:i for i,v in enumerate(x)} for x in b]
    R=[len(b[1])*len(b[2]),len(b[2]),1]
    n=len(b[0])*len(b[1])*len(b[2]); z=n
    pa=list(range(n+1));siz=[1]*(n+1)
    def find(i):
        while i!=pa[i]:
            pa[i]=pa[pa[i]];i=pa[i]
        return i
    def merge(i,j):
        nonlocal n
        i,j=find(i),find(j)
        if i!=j:
            if siz[i]<siz[j]:i,j=j,i
            pa[j]=i;siz[i]+=siz[j];n-=1
    for (i,j),rr in zip(((0,1),(0,2),(1,2)),pro):
        if not (deg[i] and deg[j]):continue
        k=3-i-j
        pi=[[(inds[i][tuple(sorted(v+(a,)))]*R[i]) for a in range(dims[i])] for v in combinations_with_replacement(range(dims[i]),deg[i]-1)]
        pj=[[(inds[j][tuple(sorted(v+(a,)))]*R[j]) for a in range(dims[j])] for v in combinations_with_replacement(range(dims[j]),deg[j]-1)]
        for row in rr:
            if len(row)==1:
                (a,b),co=next(iter(row.items()))
                for ii,jj,kk in product(pi,pj,range(len(inds[k]))): merge(ii[a]+jj[b]+kk*R[k],z)
            else:
                (a,b),(c,d)=row
                assert row[(a,b)]==-row[(c,d)]%P
                for ii,jj,kk in product(pi,pj,range(len(inds[k]))): merge(ii[a]+jj[b]+kk*R[k],ii[c]+jj[d]+kk*R[k])
    return n

def main(t):
    xs=json.load(open(f'F690_borel_triple_census_t{t}_result.json'))
    camp,amb=xs['candidates'],ambient(t); amb,es=amb
    target=3*t
    survivors=[]; hist=Counter()
    degrees=[(2,1,1),(1,2,1),(1,1,2),(2,2,0),(2,0,2),(0,2,2),(3,1,1),(1,3,1),(1,1,3),(2,2,1),(2,1,2),(1,2,2),(2,2,2)]
    for i,j,k,dim,path in xs['survivors']:
        pro=(rba(t,camp[j]),rca(t,camp[i]),rbc(t,path,amb,es))
        assert quotient(t,pro,(1,1,1))==dim
        ds=[]
        for d in degrees:
            a=quotient(t,pro,d);ds.append(a)
            if a<target:
                hist[(d,a)]+=1; break
        else:survivors.append([i,j,k,dim,path,ds])
    res={'t':t,'degrees':degrees,'pruned':[[list(k[0]),k[1],v] for k,v in hist.items()],'survivors':survivors}
    print(json.dumps(res,indent=2))
if __name__=='__main__':main(int(sys.argv[1]))
