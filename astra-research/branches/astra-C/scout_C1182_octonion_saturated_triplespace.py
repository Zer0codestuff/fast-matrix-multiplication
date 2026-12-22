#!/usr/bin/env python3
import json,math
from itertools import product,combinations
from pathlib import Path
import numpy as np
from scout_C1181_octonion_saturated_pairspace_atlas import null_basis,P
from scout_C1175_octonion_mixed_packet_atlas import rank,atoms

if __name__=='__main__':
 out=[]; rng=np.random.default_rng(1182)
 for o in json.loads(Path('C-FMM-1181-MIXED-PACKET-PAIRSPACE-SCOUT.json').read_text()):
    z=o['case'];constraints=[]
    for t in o['pairspaces']:
        i,j=t['pair'];k=3-i-j;B=np.array(t['basis']);K,_=null_basis(B)
        for b in range(8):
            c=np.zeros((len(K),8,8,8),dtype=np.int64);c[:,:,:,b]=K.reshape(-1,8,8);q=[0]+[1+(i,j,k).index(a) for a in range(3)];constraints.append(c.transpose(q).reshape(-1,512))
    U,rr=null_basis(np.concatenate(constraints,axis=0));k=len(U)
    print(z['mask'],'triple span',k,flush=True)
    flat=[]
    for i in range(3):
        H=U.reshape(k,8,8,8).transpose(0,1+i,1+(i+1)%3,1+(i+2)%3).reshape(k,8,64)
        for _ in range(2000):
            m,n=rng.choice(8,2,replace=False);p,q=rng.choice(64,2,replace=False)
            C=(H[:,m,p][:,None]*H[:,n,q][None,:]-H[:,m,q][:,None]*H[:,n,p][None,:])%P
            flat.append([int(C[a,b]+(C[b,a] if a!=b else 0))%P for a in range(k) for b in range(a,k)])
    rank2=rank(np.array(flat,dtype=np.int64));print('rank quadratics',rank2,'full',math.comb(k+1,2),flush=True)
    out.append(dict(mask=z['mask'],triplespace_dim=k,basis=U.tolist(),quad_rank=rank2,quad_max=math.comb(k+1,2)))
 Path('C-FMM-1182-MIXED-PACKET-TRIPLESPACE-SCOUT.json').write_text(json.dumps(out,indent=2)+'\n')
