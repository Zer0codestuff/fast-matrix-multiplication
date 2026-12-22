#!/usr/bin/env python3
import argparse,json
from pathlib import Path
import numpy as np
from scout_C1175_octonion_mixed_packet_atlas import atoms,rank,P
from verify_C1160_octonion_local_compression import inv

def trycase(T,b,rng,tries=3):
 extra=[]
 for i in range(3):
    n1=rank(T.transpose((i+1,((i+2)%3),i)).reshape(8,64)) if i==0 else rank(T.transpose(((i+1)%3,((i+2)%3),i)).reshape(8,64));n2=rank(T.transpose(((i+2)%3,i,(i+1)%3)).reshape(8,64));
    # Most targets are 8×8 in the pair. For smaller matching dims choose an exact row/col projection by pivots, not needed here.
    if n1!=8 or n2!=8:continue
    n=8;r=b-1;k=r-n
    TT=T.transpose((i,(i+1)%3,(i+2)%3))
    for _ in range(tries):
        W=rng.integers(-2,3,(10,8));raw=np.einsum('va,abc->vbc',W,TT,optimize=False)%P
        if rank(raw[0])<8:continue
        jj=np.array(inv(raw[0].tolist())); Z=raw[1:]@jj%P
        C=(Z[:1]@Z[1:]-Z[1:]@Z[:1])%P;rs=[rank(M) for M in C]
        if max(rs)>2*k:return dict(kind='strassen',w=W.tolist(),axis=i,ranks=rs)
        idx=[j for j,z in enumerate(rs) if z==2*k]; nm=len(idx)
        if nm<2:continue
        Q=np.zeros((n*nm,n*(nm+1)),dtype=np.int64)
        for j,h in enumerate(idx):Q[j*n:(j+1)*n,:n]=np.eye(n,dtype=np.int64);Q[j*n:(j+1)*n,n*(j+1):n*(j+2)]=-C[h]
        z=rank(Q);inter=n+nm*(2*k)-z
        if inter<k:return dict(kind='common_image',w=W.tolist(),axis=i,ranks=rs,intersection_at_most=inter,required=k)
 return None

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--budget',type=int,default=11);a=pa.parse_args()
 at=atoms();rg=np.random.default_rng(1176);records=[]
 cases=json.loads(Path('C-FMM-1175-MIXED-PACKET-ATLAS.json').read_text())['unresolved'];cases=[c for c in cases if c['budget']==a.budget]
 for c in cases:
    T=at[c['atoms']].sum(axis=0);z=trycase(T,a.budget,rg,8);records.append(dict(case=c,certificate=z))
 print('budget',a.budget,'closed',sum(z['certificate'] is not None for z in records),'out of',len(cases),flush=True)
 Path(f'C-FMM-1176-MIXED-PACKET-COMMON-IMAGES-{a.budget}.json').write_text(json.dumps(records,indent=2)+'\n')
