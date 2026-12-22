"""Finite numerical discovery pilot for rank20 in the only unsettled proper static core."""
from pathlib import Path
import itertools as it,json,time,sys
import numpy as np
from fmm_a1237_portal_native_shears import evaluation,A as chart
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
def main():
 H=json.loads(Path('FMM-A1435-disjoint-marginal-losses-final-core-result.json').read_text())
 IDS=H['large'];S=evaluation(chart['base']);F=[S[i]for i in IDS]
 X=tensor(F);I=marginal_pivots(X);Y,d=compact(X);Z=np.zeros(d)
 for t,z in Y.items():Z[t]=float(z)
 A=[np.array([[float(F[q][h].get(i,0))for q in range(len(F))]for i in I[h]])for h in range(3)]
 assert np.linalg.norm(np.einsum('ir,jr,kr->ijk',*A)-Z)<1e-10
 R=[];H0=1e6;rng=np.random.default_rng(1452);tt=time.monotonic()
 for step,(drop,eps)in enumerate(it.product([*H['extra'],*H['small']],(0.,0.015,0.06))):
    if time.monotonic()-tt>95:break
    B=[np.delete(F0,IDS.index(drop),axis=1)for F0 in A]
    if eps:B=[F0+eps*rng.normal(size=F0.shape)for F0 in B]
    err=[]
    for i in range(1600):
        for h in (0,1,2):
            a,b=(h+1)%3,(h+2)%3
            W=np.einsum('ir,jr->ijr',B[a],B[b]).reshape(d[a]*d[b],20)
            J=Z.transpose(h,a,b).reshape(d[h],d[a]*d[b])
            B[h]=np.linalg.lstsq(W,J.T,rcond=2e-13)[0].T
        if i%10==0 or i==1599:
            norm=np.linalg.norm(np.einsum('ir,jr,kr->ijk',*B)-Z)
            err.append(float(norm))
            if norm<1e-9:break
            if len(err)>20 and abs(norm-err[-8])<1e-11:break
        if i%50==0:
            norms=[np.linalg.norm(F0,axis=0).clip(1e-60)for F0 in B]
            g=(norms[0]*norms[1]*norms[2])**(1.0/3)
            B=[F0*(g/v)[None,:]for F0,v in zip(B,norms)]
    R.append(dict(drop=drop,eps=eps,it=i,error=err[-1],history=err))
    if err[-1]<H0:
        H0=err[-1]
        print('best',H0,'drop',drop,'noise',eps,'iterations',i,'time',round(time.monotonic()-tt,1),flush=True)
        with Path(f'FMM-A1452-numerical-incumbent-{step}.json').open('x')as file:json.dump(dict(drop=drop,eps=eps,error=H0,factors=[x.tolist()for x in B]),file)
        if H0<1e-9:break
 with Path('FMM-A1452-targeted-twenty-rank-pilot-result.json').open('x')as file:json.dump(dict(results=R,best=H0),file,indent=2)
if __name__=='__main__':main()
