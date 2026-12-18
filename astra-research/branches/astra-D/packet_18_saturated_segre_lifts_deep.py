"""Enumerate projective mod 3^k lifts of Segre points in saturated rational flattening images."""
from collections import defaultdict, Counter
from itertools import product
from pathlib import Path
import contextlib,io,json,sys
import numpy as np
from sympy import Matrix
with contextlib.redirect_stdout(io.StringIO()):
 import packet_18_dual_envelope as D
from packet_six_tangent_rank import projective
sys.path.insert(0,str(Path('../astra-A').resolve()))
from fmm_a26_integral_smith_basis import smith
P=D.P

def rank_ones(S, cap=4):
    R,n,m=S.shape
    out=[]
    for c in projective(R):
        t=np.array(c,dtype=np.int64)
        M=(np.einsum('t,tij->ij',t,S)%3)
        v=np.argwhere(M)
        assert len(v)
        a,b=map(int,v[0])
        def minor(Z):return Z[a,b]*Z-Z[:,b,None]*Z[a,None,:]
        if (minor(M)%3).any():continue
        ix=int(np.flatnonzero(t)[0])
        X=np.array([p[:ix]+(0,)+p[ix:] for p in product(range(3),repeat=R-1)],dtype=np.int64)
        J=(M[a,b]*S+M.reshape(1,n,m)*S[:,a,b].reshape(R,1,1)-S[:,:,b,None]*M[None,a,None,:]-M[None,:,b,None]*S[:,a,None,:])%3
        Y=(X@J.reshape(R,n*m))%3
        dic=defaultdict(list)
        for k,r in enumerate(Y.astype(np.int8)):dic[r.tobytes()].append(X[k])
        pows=[t.copy()];counts=[1]
        q=3
        for ell in range(2,cap+1):
            t0=[]
            for l in pows:
                G=np.einsum('t,tij->ij',l,S)%(3*q)
                w=minor(G)
                assert not (w%q).any()
                v=(-w//q)%3
                for d in dic.get(v.astype(np.int8).tobytes(),[]):
                    rr=l+q*d
                    assert not (minor(np.einsum('t,tij->ij',rr,S)%(3*q))%(3*q)).any()
                    t0.append(rr)
            q*=3;counts.append(len(t0));pows=t0
            if len(pows)>=12500:break
            if not pows:break
        row=dict(residue_coeff=t.tolist(),tangent_kernel=len(dic[bytes(n*m)]),counts=counts,
                 projective_lifts=[r.tolist() for r in pows[:6]])
        print(row,flush=True)
        out.append(row)
    return out

if __name__=='__main__':
    Z=P.ZZ;O=[]
    for ax in (1,):
        q,p=(ax+1)%3,(ax+2)%3
        F=np.transpose(Z,(ax,q,p)).reshape(Z.shape[ax],-1)
        n,m=Z.shape[q],Z.shape[p]
        w,B,C=smith(F.T.tolist())
        assert len(w)==Matrix(F.tolist()).rank()
        S=np.asarray(B,dtype=np.int64).reshape(len(w),n,m)
        A=rank_ones(S,cap=9)
        out=dict(axis=ax,dims=[n,m],rank=len(w),p3_projective_lifts=A)
        print('axis',ax,Counter(tuple(t['counts']) for t in A),flush=True)
        O.append(out)
        Path('packet_18_saturated_segre_lifts_deep_result.json').write_text(json.dumps(O,indent=2)+'\n')
