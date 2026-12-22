#!/usr/bin/env python3
"""Find common physical factor rays available to the 48 integral 2×2 leaf algorithms."""
from itertools import combinations
from pathlib import Path
import numpy as np,json
from verify_D873_DPS48_full_tangent import mod
def main():
 E=json.loads(Path('verify-D1040-DPS48-all-ring-336-block-tape.json').read_text())
 X=np.array([A['integer_primitive_outer_maps']for A in E['all_primitive_outer_map_contents']],np.int64)
 assert X.shape==(48,3,16,4,4)
 Z=[X[:,a].transpose(0,2,1,3).reshape(48,4,64)if a<2 else X[:,a].transpose(0,3,1,2).reshape(48,4,64)for a in range(3)]
 P=1009;O=[]
 for i,j in combinations(range(48),2):
   C=[]
   for a in range(3):
     H=np.vstack((Z[a][i],Z[a][j]))
     if mod(H%P,P).rank()==8:continue
     R,n=mod(H.T%P,P).nullspace()
     if not n:continue
     J=np.array(R.entries(),np.int64).reshape(8,8).T[:n]
     F=J[:,:4]@Z[a][i]%P
     assert not np.any((J[:,4:]@Z[a][j]+F)%P)
     C.append(dict(axis=a,dim=n,coordinates=J.tolist()))
   if C:O.append(dict(slots=[i,j],intersections=C))
 K0=[d for d in O if len(d['intersections'])>1]
 print('pairs with any',len(O),'two or three',len(K0),K0[:3],flush=True)
 f=Path('scout-D1043-DPS48-48-block-plane-intersections.json');f.write_text(json.dumps(dict(prime=P,trials=O),indent=2)+'\n')
if __name__=='__main__':main()
