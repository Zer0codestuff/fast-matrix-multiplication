#!/usr/bin/env python3
'''Local subset rigidity in the lone hard release-five fibre, preserving included old Gs.'''
from residual_rank17_subset_search import analyse,system,solve,rank,D
from residual_rank17_saturated_pencil_exact import precise
from residual_structure import xor_words
from itertools import combinations
from collections import Counter
from pathlib import Path
import json,sys,random

def main(limit,selected):
    p=D/'residual_release5_hard_population_201.in';X=list(map(int,p.read_text().split()));nc=22;P=1+3*nc;X=X[selected*P:(selected+1)*P];assert X[0]==nc
    Z=[tuple(X[i:i+3]) for i in range(1,len(X),3)];assert len(Z)==nc
    for k in range(3):
        a,b=(k+1)%3,(k+2)%3
        assert rank([sum((v[b] if v[a]>>i&1 else 0)<<(11*i) for i in range(11)) for v in Z])==nc
    H=[];rng=random.Random(53411)
    G=tuple(range(17,22))
    for r in range(limit+1):
        C=Counter();left=[]
        for U in combinations(range(17),r):
            X=U+G;kind,lo,d=analyse(Z,X,rng,16)
            if kind!='unclosed':C[kind]+=1;continue
            from residual_local_pencil_exact_slack1 import pencil,test,unfold
            u=r+4;kpair=[k for k in range(3) if d[k] in (u-1,u)]
            if kpair:
                k=max(kpair,key=lambda x:d[x]); m,n=(k+1)%3,(k+2)%3
                T0=[[Z[i][j] for i in X] for j in range(3)];Lin=[system(T) for T in T0]
                B=[[x for x,v in S.values()] for S in Lin];L0=[system(x) for x in B]
                T=[[solve(L0[j],x) for x in W] for j,W in enumerate(T0)]
                P,a,b=pencil(T[m],T[n],T[k]);ans,W=test(P,a,b,u)
                if W is None:C[ans]+=1;continue
                V=unfold(P,W,a,b);Y=[]
                for x,y,z in V:
                    p=[0,0,0]
                    for i,j in ((m,x),(n,y),(k,z)):p[i]=xor_words(B[i][u] for u in range(len(B[i])) if j>>u&1)
                    Y.append(tuple(p))
                import itertools
                def ev(A):return [xor_words((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in A) for i,j,k in itertools.product(range(11),repeat=3)]
                assert ev(Y)==ev([Z[i] for i in X]);R=[Z[i] for i in range(len(Z)) if i not in X]+Y
                assert len(R)<=21
                (D/'residual_release5_binary_rank21_verified_local.json').write_text(json.dumps({'terms':R,'replaced_subset':X,'seed':selected},separators=(',',':'))+'\n')
                print('VERIFIED RANK≤21',len(R),'mode',k,'subset',X,flush=True);return
            else:C['unclosed']+=1
            left.append((U,d))
        print('native r',r,'stats',dict(C),'sample',left[:3],flush=True)
        H.append({'r':r,'counts':dict(C),'leftovers':left})
    (D/('residual_release5_subset_201_'+str(selected)+'_0_'+str(limit)+'.json')).write_text(json.dumps(H,separators=(',',':'))+'\n')
if __name__=='__main__':main(*map(int,sys.argv[1:]))
