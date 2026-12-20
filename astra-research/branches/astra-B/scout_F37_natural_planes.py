"""Restrict the F37 natural exact jets to coordinate planes and fit rational factors."""
from pathlib import Path
from itertools import product,combinations
import numpy as np
import json,time,sys
from scout_DPS48_fixed_leg_vector_pade import search
def run(p,maxdeg):
    S=json.loads(Path(f'4x4x4_48_201_public_rank16_natural_multichart_{maxdeg}-p{p}.json').read_bytes());O=[];tm=time.monotonic()
    P=[(i,j,m)for i,j in product(range(1,6),repeat=2)for m in ('total','rect')if(i+j<=maxdeg-3)]
    P.sort(key=lambda q:(q[0]+q[1],max(q[0],q[1]),q[2]=='rect'));P=[(0,0,'total')]+P
    for a,b in combinations(range(4),2):
        X={(g[a],g[b]):np.asarray(V,dtype=np.int64)for g,V in zip(S['indices'],S['series'],strict=True)if all(g[i]==0 for i in range(4)if i not in (a,b))}
        groups=[]
        for r,i in product(range(16),range(3)):
            V={g:U[24*r+8*i:24*r+8*(i+1)]for g,U in X.items()};found=None
            for n,m,mode in P:
                W=search(V,p,maxdeg,mode,n,m)
                if W is not None:
                    found=W;break
            groups.append(found)
        J=dict(axes=(a,b),factors=groups,fit=sum(r is not None for r in groups));O.append(J)
        print((a,b),J['fit'],[(r,g['caps'],g['mode'])for r,g in enumerate(groups)if g][:10],time.monotonic()-tm,flush=True)
        Path(f'DPS48-F37-PLANES-PADE-d{maxdeg}-p{p}.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
