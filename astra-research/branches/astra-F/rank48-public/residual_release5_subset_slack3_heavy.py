#!/usr/bin/env python3
'''Exact heavy-bucket upper bounds for the local rank13 questions with a 10D pencil.'''
from pathlib import Path
from itertools import combinations
from collections import Counter
from residual_rank17_subset_search import system,solve,rank,D
from residual_structure import xor_words
from residual_local_pencil_exact_slack1 import pencil,test,hull,splits
import json,sys,time

def main():
    z=list(map(int,(D/'residual_release5_hard_population_201.in').read_text().split()))[1:67];Z=[tuple(z[i:i+3]) for i in range(0,len(z),3)]
    L=[int(x.split()[2]) for x in (D/'residual_release5_subset_koszul_wider_201_9.log').read_text().splitlines() if x.startswith('left ')]
    sols=[]
    for mask in L:
        I=[i for i in range(17) if mask>>i&1]+list(range(17,22));u=13
        T0=[[Z[i][j] for i in I] for j in range(3)];Lin=[system(T) for T in T0]
        B=[[x for x,v in S0.values()] for S0 in Lin];L0=[system(x) for x in B];d=list(map(len,B));k=d.index(max(d));a0,b0=(k+1)%3,(k+2)%3
        assert d[k]==10;T=[[solve(L0[j],x) for x in W] for j,W in enumerate(T0)]
        P,a,b=pencil(T[a0],T[b0],T[k]);W0=hull(P)
        MR=lambda x:rank([(x>>(b*i))&((1<<b)-1) for i in range(a)])
        R1=[v for v in W0 if MR(v)==1];d0=rank(R1)
        K=sorted(system(P).items(),reverse=True);K0=sorted(system(R1).items(),reverse=True)
        def rem(v,K0):
            for k,(b,w) in K0:
                if v>>k&1:v^=b
            return v
        S={}
        for v in W0:
            if MR(v)!=2 or not rem(v,K0):continue
            for a1 in splits(v,a,b,2):
                j=rem(a1,K)
                if j:S.setdefault(j,set()).add(a1)
        H=[(rank(R1+list(V))-d0,k,list(V)) for k,V in S.items()];H.sort(reverse=True)
        D0={k:(r,V) for r,k,V in H if r>=2};keys=list(D0);D1=set();MX=d0+7;hist=Counter();crit=[]
        def check(S0):
            nonlocal MX
            W=tuple(sorted(hull(S0)[1:]));assert len(W)<=7
            if W in D1:return
            D1.add(W);d0p=[v for v in W if v in D0];x=rank(R1+[v for k in d0p for v in D0[k][1]])+7-len(d0p)
            MX=max(MX,x);hist[x]+=1
            if x>=13 and len(crit)<10:crit.append(W)
        for a1 in keys:check([a1])
        for x,y in combinations(keys,2):check([x,y])
        for x,y,z in combinations(keys,3):
            if x^y!=z:check([x,y,z])
        print('subset',mask,'dims',d,'rank-one base',d0,'heavy buckets',len(D0),'best optimistic rank',MX,'planes',len(D1),'h1 gain',max((v[0]+d0 for v in D0.values()),default=0),flush=True)
        sols.append({'subset':I,'mask':mask,'dims':d,'base':d0,'heavy':len(D0),'max_optimistic':MX,'histogram':dict(hist),'critical':crit})
    print('global summary',Counter(x['max_optimistic']>=13 for x in sols),flush=True)
    (D/'residual_release5_subset_slack3_heavy_201.json').write_text(json.dumps(sols,separators=(',',':'))+'\n')
if __name__=='__main__':main()
