#!/usr/bin/env python3
"""Prioritize the local tensors with two inequivalent native 13-term decompositions."""
from local_koszul_bounds import *

if __name__=='__main__':
    A=json.loads((H/'pair49_deep_removals_classified_n13_unpeeled.json').read_text())
    F=json.loads((H/'pair49_n13_tensor_iso_replay.json').read_text())
    Z=[]
    for d in F:
        i,j=d['source'],d['target'];x=A[i];T=x['terms'];R=x['rank_type']
        assert d['verified_all_coefficients']
        B=rank_bounds(T,R);r=12
        W={'lower':B[0][0],'best':B[:6],'substitution':[],'distinct_cuts':[]}
        done=B[0][0]>r
        if not done:
          for m in range(3):
            D={};cnt=0;distinct=True
            for u in range(1,1<<R[m]):
                U,Q=projected(T,R,m,[u]);w=threshold_bound(U,Q,r,m);D[u]=w
                if w[0]<r:cnt+=1
                if w[0]<r-1:distinct=False;break
            W['substitution'].append((m,cnt,distinct,D))
            if distinct and cnt<r:done=True;break
        x['certificate']=W;x['proved_no_binary']=done
        x['unpeeled_type']=i;x['equivalent_type']=j
        Z.append(x)
        print(i,j,x['rank_type'],'base',B[0],'labels',[(m,k,j) for m,k,j,D in W['substitution']],'closed',done,'masks',len(x['masks']),len(A[j]['masks']),flush=True)
    (H/'pair49_n13_deep_iso_targets.json').write_text(json.dumps({'types':Z},separators=(',',':'))+chr(10))
