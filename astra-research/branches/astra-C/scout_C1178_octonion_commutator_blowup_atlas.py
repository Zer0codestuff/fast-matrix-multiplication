#!/usr/bin/env python3
"""Rank-r ⇒ compact compression of each fixed-slice commutator space; test exact blowups."""
import argparse,json
from pathlib import Path
import numpy as np
from scout_C1175_octonion_mixed_packet_atlas import atoms,rank,P
from verify_C1160_octonion_local_compression import inv

def trycase(T,b,rng,tries=3):
 for i in range(3):
    n=8;r=b-1;k=r-n
    TT=T.transpose((i,(i+1)%3,(i+2)%3))
    for _ in range(tries):
        W=rng.integers(-2,3,(10,8));raw=np.einsum('va,abc->vbc',W,TT,optimize=False)%P
        if rank(raw[0])<8:continue
        jj=np.array(inv(raw[0].tolist())); Z=raw[1:]@jj%P
        C=(Z[:1]@Z[1:]-Z[1:]@Z[:1])%P;
        for d in (2,3,4,5):
            X=rng.integers(-2,3,(len(C),d,d)); M=sum(np.kron(W,Y) for W,Y in zip(C,X)); rr=rank(M)
            if rr>2*k*d:return dict(w=W.tolist(),axis=i,blowup=X.tolist(),rank=rr,cap=2*k*d)
 return None

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--budget',type=int,default=12);a=pa.parse_args()
 at=atoms();rg=np.random.default_rng(1178);records=[]
 p=Path(f'C-FMM-1176-MIXED-PACKET-COMMON-IMAGES-{a.budget}.json');
 if p.exists():cases=[z['case'] for z in json.loads(p.read_text()) if z['certificate'] is None]
 else:cases=[c for c in json.loads(Path('C-FMM-1175-MIXED-PACKET-ATLAS.json').read_text())['unresolved'] if c['budget']==a.budget]
 for c in cases:
    T=at[c['atoms']].sum(axis=0);z=trycase(T,a.budget,rg,8);records.append(dict(case=c,certificate=z))
 print('budget',a.budget,'closed',sum(z['certificate'] is not None for z in records),'out of',len(cases),flush=True)
 Path(f'C-FMM-1178-MIXED-PACKET-COMMUTATOR-BLOWUPS-{a.budget}.json').write_text(json.dumps(records,indent=2)+'\n')
