"""Compare the saturated rational pair spaces with finite residue extensions."""
from pathlib import Path
import contextlib,io,json,sys
import numpy as np
from sympy import Matrix
with contextlib.redirect_stdout(io.StringIO()):
 import packet_18_dual_envelope as D
from packet_six_tangent_rank import echelon,is1,projective
sys.path.insert(0,str(Path('../astra-A').resolve()))
from fmm_a26_integral_smith_basis import smith
P=D.P

def cert():
    Z=P.ZZ;out=[]
    for ax in range(3):
        q,p=(ax+1)%3,(ax+2)%3
        F=np.transpose(Z,(ax,q,p)).reshape(Z.shape[ax],-1)
        n,m=Z.shape[q],Z.shape[p]
        w,B,C=smith(F.T.tolist())
        assert len(w)==Matrix(F.tolist()).rank()
        E=echelon([[x%3 for x in t] for t in B])
        assert len(E)==len(B)
        rank1=[]
        if len(B)<=10:
            K=np.asarray(E,dtype=np.int64)
            for t in projective(len(B)):
                G=np.asarray(t)@K%3
                if is1(G,n,m):rank1.append(G.tolist())
        compact=[r.reshape(n,m)[:P.ds[q],:P.ds[p]].ravel().tolist() for r in np.asarray(E,dtype=np.int64)]
        S=echelon(compact)
        rows=[*D.L0.values(),*list(D.GG.items())[2091][1]]
        W0=echelon([r[0] for r in rows])
        intersection=len(S)+len(W0)-len(echelon([*S,*W0])) if ax==1 else None
        obj=dict(axis=ax,shape=Z.shape,rank_Q=len(w),smith_diagonal=w,saturated_mod3_rankone=len(rank1),
           saturated_mod3_rankone_span=len(echelon(rank1)),projected_dim=len(S),extension2091_intersection=intersection)
        print(obj,flush=True);out.append(obj)
    Path('packet_18_exact_span_vs_residue_result.json').write_text(json.dumps(out,indent=2,default=lambda u:int(u))+'\n')
if __name__=='__main__':cert()
