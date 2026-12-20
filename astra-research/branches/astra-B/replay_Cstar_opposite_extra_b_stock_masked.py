"""Rebase, mask, and identically compress an exact ordinary comparator."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from pathlib import Path
import gzip,json,sys
from replay_E35_Cstar_opposite_half_zero_core_physical import raw
from install_E51_column_aggregate import load,read,normalize
from E35_logical_potential_merge_search import compressed
from E35_odd_triangle_star_potential_materialize import verify
import materialize_B_E35_76_nested_public_leaves as B

def run(d,m,b,file):
    S,M,G,H=raw(d,m,1,bmode=b,geometry_only=True)
    s,T=B.orient(B.raw(file),S);assert s==S
    PX=[]
    for k in range(3):
        q=(k+1)%3;a,c=S[k],S[q]
        PX.append([tuple((i*c+j,u*v)for i,u in G[k][h]for j,v in H[q][i0]if i*c+j not in M[k])for h,i0 in product(range(a),range(c))])
    U=[];drop=[0]*3
    for w,Q in T:
        X=[]
        for k,V in enumerate(Q):
            W=defaultdict(F)
            for i,c in V:
                for j,u in PX[k][i]:W[j]+=u*c
            t,A=normalize(W)
            if not t:drop[k]+=1;break
            w*=t;X.append(tuple(A))
        if len(X)==3:U.append((w,tuple(X)))
    R,P=compressed(U);s='x'.join(map(str,S))+f'_m{len(R)}_Q_B-E35-OPPOSITE-B{b}-EXACT-ORDINARY-REPROJECTED-m{m}'
    D=verify(S,R,s,M)
    J=dict(shape=S,marks=m,B=b,source=str(file),source_rank=len(T),after_projection=len(U),after_common_leg=len(R),compression=P,ordered_zeros=drop,physical=D,masks=[sorted(Z)for Z in M],scope='exact clipping of same physical holes onto ordinary full seed, same common-leg compressor; no reused logical ghost or face pivots')
    Path(s+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k!='masks'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
