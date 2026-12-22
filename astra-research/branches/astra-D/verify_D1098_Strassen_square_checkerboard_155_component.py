#!/usr/bin/env python3
"""Short, replayable certificate of one 155-dimensional irreducible component."""
from pathlib import Path
from itertools import product
import numpy as np,json,hashlib
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
from scout_D1079_Strassen_squared_one_sided_component import make
from verify_D1083_Strassen_square_marked_mixed_components import gm,q,P
from verify_D1080_Strassen_square_two_components import mdet
from verify_D1094_Strassen_square_checkerboard_components import sample,tangent
def main():
 E=np.zeros((16,16,16),np.int64)
 for i,j,k in product(range(4),repeat=3):E[4*i+j,4*j+k,4*k+i]=1
 X,_=standard();X=X.reshape(7,3,2,2)
 R=np.stack([X[:,a]@X[:,(a+1)%3]@X[:,(a+2)%3]for a in range(3)],axis=1)
 Q,U,V,G,rows,cols,r,c=sample(X,R,(0,1),(0,1),109441,False)
 assert all(max(v)>4 for v in rows+cols)
 assert np.array_equal(E,q(np.einsum('ti,tj,tk->ijk',*Q.reshape(49,3,16).transpose(1,0,2))))
 J=make(Q);L=tangent(X,R,Q,U,V,r,c)
 A=mdet(L,P);B=mdet(J,P)
 assert A['order']==155 and B['order']==2197
 f=Path('verify-D1098-Strassen-square-checkerboard-155-component.json')
 b=json.dumps(dict(marker_rows=r,marker_columns=c,gauges=G,rows=rows,cols=cols,
                   family_minor=A,full_jacobian_minor=B),separators=(',',':'))+'\n'
 f.write_text(b);print(hashlib.sha256(b.encode()).hexdigest())
if __name__=='__main__':main()
