#!/usr/bin/env python3
"""Replay the 48 integral 2×2 block maps independently of the inner Strassen tape."""
from pathlib import Path
import numpy as np,json,hashlib
from itertools import product

def main():
 P=Path('verify-D1040-DPS48-all-ring-336-block-tape.json');X=json.loads(P.read_text())
 Z=np.array([A['integer_primitive_outer_maps']for A in X['all_primitive_outer_map_contents']],np.int64)
 assert Z.shape==(48,3,16,4,4) and all(A['content']=='1'for A in X['all_primitive_outer_map_contents'])
 order=np.array([8*(2*i+r)+2*j+s for i,j,r,s in product(range(4),range(4),range(2),range(2))])
 U=np.zeros((48,3,4,64),np.int64)
 for s in (0,1):
   U[:,s, :,order]=Z[:,s].transpose(0,2,1,3).reshape(48,4,64).transpose(2,0,1)
 U[:,2,:,order]=Z[:,2].transpose(0,3,1,2).reshape(48,4,64).transpose(2,0,1)
 # Every elementary 2x2 block product inserted into its legitimate output.
 T=np.zeros((64,64,64),np.int64)
 for i,j,k in product(range(2),repeat=3):
   T+=np.einsum('ti,tj,tk->ijk',U[:,0,2*i+j],U[:,1,2*j+k],U[:,2,2*i+k])
 E=np.zeros_like(T)
 for i,j,k in product(range(8),repeat=3):E[8*i+j,8*j+k,8*i+k]=1
 assert np.array_equal(T,E)
 sizes=(2,2,2);r=7;notes=[]
 for h in range(5):
    notes.append(dict(n=sizes[0],exact_upper_bound=r))
    r*=48;sizes=tuple(4*x for x in sizes)
 v=dict(block_maps_sha=hashlib.sha256(P.read_bytes()).hexdigest(),all_262144_coefficients_exact=True,
    independent_leaf_expansion='classical eight 2x2 monomials, not Strassen',
    universal_integer_linear_maps=48,leaf_base_format=[2,2,2],same_indices_pole_repairs=True,
    rectangular_relation='R(8a,8b,8c)<=48 R(2a,2b,2c), all a,b,c positive and any unital ring',
    sample_square_recursive_upper_bounds=notes)
 f=Path('verify-D1042-DPS48-universal-granular-dilation.json');s=json.dumps(v,indent=2)+'\n';f.write_text(s)
 print(f,hashlib.sha256(s.encode()).hexdigest(),notes,flush=True)
if __name__=='__main__':main()
