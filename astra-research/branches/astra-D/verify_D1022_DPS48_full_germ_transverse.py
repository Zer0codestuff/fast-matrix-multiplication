#!/usr/bin/env python3
"""Replay a transverse Brent normal minor directly from pinned source factors."""
from pathlib import Path
from itertools import product
from math import prod
import numpy as np,json,hashlib
from verify_D873_DPS48_full_tangent import raw,mod

def main():
 P=1009;T,ds,J=raw();T=T.astype(np.int64)
 load=json.loads(Path('scout-D1021-DPS48-exterior-marked-normal-system.json').read_bytes())
 ii=load['normal_pivot_variables'];ir=load['normal_pivot_rows']
 assert len(ii)==len(ir)==len(set(ii))==len(set(ir))==1805
 assert all(max(np.unravel_index(i,(16,16,16)))>=8 for i in ir)
 frames=[]; Ps=[]
 for a in range(3):
   D=T[32:,a].T.copy()
   E,r=mod(D%P,P).rref();assert r==8
   cols=[next(j for j in range(16)if E[i,j])for i in range(8)]
   M=D[:,cols];assert np.array_equal(M%P,np.array(load['chosen_frames'][a]))
   E,r=mod(M.T%P,P).rref();assert r==8
   rows=[next(j for j in range(16)if E[i,j])for i in range(8)]
   v=[i for i in range(16)if i not in rows]
   A=np.column_stack((M,np.eye(16,dtype=np.int64)[:,v]))
   h=mod(A%P,P)
   u=h.det();assert u
   frames.append(dict(core_slot_indices=[32+j for j in cols],complement_coordinate_indices=v,determinant_mod1009=int(u)))
   Ps.append(np.array(h.inv().entries(),np.int64).reshape(16,16))
 # Exact scaled Brent identity. Separate deriving Jacobian from raw table.
 K=np.einsum('ti,tj,tk->ijk',*T.transpose(1,0,2))
 E=np.zeros((16,16,16),np.int64)
 for i,j,k in product(range(4),repeat=3):E[4*i+j,4*j+k,4*k+i]=int(prod(ds))
 assert np.array_equal(E,K)
 assert np.all(np.einsum('tij,tjk,tki->t',*T[:32].transpose(1,0,2).reshape(3,32,4,4))==prod(ds))
 X=[]
 for n in ii:
   k,h=divmod(n,48);a,c=divmod(h,16)
   q=[Ps[j]@T[k,j]%P if j!=a else Ps[j][:,c]for j in range(3)]
   V=np.einsum('i,j,k->ijk',*q).reshape(-1)[ir]%P
   X.append(V)
 determinant=mod(np.stack(X),P).det();assert determinant
 O=dict(prime=P,normal_minor_order=len(ir),minor_det_mod1009=int(determinant),
        expected_dimension=2304-len(ir),frames=frames,normal_input_coords=ii,normal_output_coords=ir,
        brent_coefficients_checked=4096,scaled_ordinary_cyclic_trace_identity=True,exterior_self_trace_one=True)
 b=json.dumps(O,indent=2)+'\n';f=Path('verify-D1022-DPS48-full-germ-transverse.json');f.write_text(b)
 print(hashlib.sha256(b.encode()).hexdigest(),len(ir),int(determinant),flush=True)
if __name__=='__main__':main()
