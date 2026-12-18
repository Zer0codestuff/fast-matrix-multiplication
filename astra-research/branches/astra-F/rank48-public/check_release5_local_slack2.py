#!/usr/bin/env python3
'''Replay exact two-direction tests on remaining subset candidates.''' 
import sys,json
from pathlib import Path
from residual_rank17_subset_search import system,solve,rank,D
from residual_structure import xor_words
from residual_local_pencil_exact_slack1 import pencil,test_slack2,unfold
from collections import Counter
from itertools import product

def main(seed,limit):
    A=list(map(int,(D/'residual_release5_hard_population_201.in').read_text().split()));P=67;A=A[seed*P:(seed+1)*P];assert A[0]==22
    Z=[tuple(A[i:i+3]) for i in range(1,len(A),3)]
    name=D/f'residual_release5_subset_201_{seed}_0_{limit}.json' if len(sys.argv)<4 else D/sys.argv[3]
    X=json.loads(name.read_text());result=[]
    for rec in X:
        r=rec['r'];u=r+4;stats=Counter();left=[]
        for S,d in rec['leftovers']:
            if max(d)!=u-2:left.append((S,d));stats['not checked']+=1;continue
            k=d.index(max(d));m,n=(k+1)%3,(k+2)%3;I=S+list(range(17,22))
            T0=[[Z[i][j] for i in I] for j in range(3)];Lin=[system(T) for T in T0]
            B=[[x for x,v in S0.values()] for S0 in Lin];L0=[system(x) for x in B]
            T=[[solve(L0[j],x) for x in W] for j,W in enumerate(T0)]
            P,a,b=pencil(T[m],T[n],T[k]);ans,W=test_slack2(P,a,b);stats[ans]+=1
            if W:
                V=unfold(P,W,a,b);Y=[]
                for x,y,z in V:
                    p=[0,0,0]
                    for i,j in ((m,x),(n,y),(k,z)):p[i]=xor_words(B[i][u] for u in range(len(B[i])) if j>>u&1)
                    Y.append(tuple(p))
                def ev(A):return [xor_words((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in A) for i,j,k in product(range(11),repeat=3)]
                assert ev(Y)==ev([Z[i] for i in I]);R=[Z[i] for i in range(len(Z)) if i not in I]+Y
                assert len(R)<=21
                (D/'residual_release5_binary_rank21_verified_local.json').write_text(json.dumps({'terms':R,'replaced_subset':I,'seed':seed},separators=(',',':'))+'\n')
                print('VERIFIED RANK≤21',len(R),'mode',k,'subset',I,flush=True);return
            if not ans.startswith('no '):left.append((S,d))
        if rec['leftovers']:print('native r',r,'stats',dict(stats),'left',len(left),flush=True)
        result.append({'r':r,'counts':dict(stats),'leftovers':left})
    (D/('residual_release5_subset_slack2_201_'+str(seed)+'_0_'+str(limit)+'.json')).write_text(json.dumps(result,separators=(',',':'))+'\n')
if __name__=='__main__':main(*map(int,sys.argv[1:3]))
