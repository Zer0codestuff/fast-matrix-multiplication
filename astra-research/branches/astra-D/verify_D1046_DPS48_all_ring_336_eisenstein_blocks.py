#!/usr/bin/env python3
"""Absorb the two odd denominators by integer lattice changes within their 2x2 products."""
from pathlib import Path
import numpy as np,json,hashlib
from itertools import product

def main():
 P=Path('scout-D1045-DPS48-noncentral-eisenstein-block-integer-tape.json');X=json.loads(P.read_text())
 Z=[];R=[]
 for h,r in enumerate(X['all_primitive_outer_map_contents']):
    assert r['slot']==h
    Ss=np.array(r['integer_primitive_outer_maps'],np.int64).reshape(3,16,2,2,2,2)
    if h not in (40,42):assert r['content']=='1'
    elif h==40:
       assert r['content']=='1/7'
       p=7;G=np.array([[1,0],[2,1]],np.int64);Gi=np.array([[1,0],[-2,1]],np.int64)
       D=np.diag([1,p]);M=G@D
       V=np.einsum('ac,bcdij->badij',Gi,Ss[0]);assert not np.any(V[:,1]%p)
       V[:,1]//=p
       W=np.einsum('bijcd,cf->bijfd',Ss[2],M)
       assert not np.any(W%p)
       Ss[0]=V;Ss[2]=W//p
       # Exact pointwise matrix factor identities, using only small integer cells.
       assert np.array_equal(np.einsum('ac,bcdij->badij',M,Ss[0]),np.array(r['integer_primitive_outer_maps'],np.int64).reshape(3,16,2,2,2,2)[0])
       R.append(dict(slot=h,prime=p,side='left',inner_lattice=M.tolist(),all_input_and_output_divisions_exact=True))
    else:
       assert r['content']=='1/7'
       p=7;G=np.array([[1,3],[0,1]],np.int64);Gi=np.array([[1,-3],[0,1]],np.int64)
       D=np.diag([1,p]);M=D@G
       V=np.einsum('badij,dc->bacij',Ss[1],Gi);assert not np.any(V[:,:,1]%p)
       V[:,:,1]//=p
       W=np.einsum('bijcd,fd->bijcf',Ss[2],M)
       assert not np.any(W%p)
       Ss[1]=V;Ss[2]=W//p
       assert np.array_equal(np.einsum('badij,dc->bacij',Ss[1],M),np.array(r['integer_primitive_outer_maps'],np.int64).reshape(3,16,2,2,2,2)[1])
       R.append(dict(slot=h,prime=p,side='right',inner_lattice=M.tolist(),all_input_and_output_divisions_exact=True))
    Z.append(dict(slot=h,content='1',integer_primitive_outer_maps=Ss.reshape(3,16,4,4).tolist()))
 A=dict(source_sha=hashlib.sha256(P.read_bytes()).hexdigest(),repairs=R,all_primitive_outer_map_contents=Z)
 f=Path('verify-D1046-DPS48-all-ring-336-Eisenstein-block-tape.json');s=json.dumps(A,separators=(',',':'))+'\n';f.write_text(s)
 print(f,hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
