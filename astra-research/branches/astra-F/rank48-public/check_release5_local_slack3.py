#!/usr/bin/env python3
'''Close the remaining nine-native subset cases by exact slack-three quotients.'''
from residual_local_pencil_exact_slack1 import pencil,unfold
from residual_local_pencil_exact_slack3 import test
from residual_rank17_subset_search import system,solve,rank,D
from residual_structure import xor_words
from itertools import product
import sys,json,time

def main():
    z=list(map(int,(D/'residual_release5_hard_population_201.in').read_text().split()))[1:67];Z=[tuple(z[i:i+3]) for i in range(0,len(z),3)]
    L=[int(x.split()[2]) for x in (D/'residual_release5_subset_koszul_wider_201_9.log').read_text().splitlines() if x.startswith('left ')]
    old_path=D/'residual_release5_subset_slack3_finish_201.log'
    H=[[int(q.split()[1]),q.split(' elapsed')[0].split(' ',2)[2]] for q in old_path.read_text().splitlines() if q.startswith('subset ') and 'exact no rankone' in q]
    resolved={p for p,v in H}
    L=[p for p in L if p not in resolved]
    print('reused exact cases',len(resolved),'remaining',L,flush=True)
    tic=time.monotonic()
    for p in L:
        I=[i for i in range(17) if p>>i&1]+list(range(17,22));A=[[Z[i][m] for i in I] for m in range(3)];B=[[v for v,_ in system(x).values()] for x in A];B0=[system(x) for x in B];k=max(range(3),key=lambda j:len(B[j]));a,b=(k+1)%3,(k+2)%3
        T=[[solve(B0[i],v) for v in f] for i,f in enumerate(A)];P,s,t=pencil(T[a],T[b],T[k]);ans,V=test(P,s,t)
        print('subset',p,ans,'elapsed',round(time.monotonic()-tic,1),flush=True);H.append([p,ans])
        if V:
            W=unfold(P,V,s,t);Y=[]
            for x,y,z in W:
                U=[0]*3
                for m,w in ((a,x),(b,y),(k,z)):U[m]=xor_words(v for i,v in enumerate(B[m]) if w>>i&1)
                Y.append(tuple(U))
            def ev(A):return [xor_words((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in A) for i,j,k in product(range(11),repeat=3)]
            assert ev(Y)==ev([Z[i] for i in I]);R=[Z[i] for i in range(len(Z)) if i not in I]+Y;assert len(R)<=21
            (D/'residual_release5_binary_rank21_verified_local.json').write_text(json.dumps({'terms':R,'replaced_subset':I,'seed':0},separators=(',',':'))+'\n')
            print('VERIFIED RANK≤21',len(R),I,flush=True);return
    (D/'residual_release5_subset_slack3_finish_201.json').write_text(json.dumps(H,separators=(',',':'))+'\n')
    print('summary',len(H),sum(a.startswith('exact no') for _,a in H),flush=True)
if __name__=='__main__':main()
