"""Bounded numerical discovery only, then literal exact rational verification of any recovered factorization."""
from pathlib import Path
import itertools as it,json,time,os
from fractions import Fraction as Q
import numpy as np
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
def main():
 P=json.loads(Path('FMM-A1726-reciprocal-seed-one-plus-frontier-result.json').read_text())
 I=next(z['literal']for z in P['peels']if len(z['literal'])==14 and z['shape'][0]==10)
 _,S=read(P['source']);F=[S[i]for i in I];X=tensor(F)
 H=marginal_pivots(X);Y,d=compact(X);Z=np.zeros(d)
 for t,z in Y.items():Z[t]=float(z)
 A=[np.array([[float(F[q][h].get(i,0))for q in range(len(F))]for i in H[h]])for h in range(3)]
 assert np.linalg.norm(np.einsum('ir,jr,kr->ijk',*A)-Z)<1e-10
 R=[];best=float('inf');rng=np.random.default_rng(1727);tt=time.monotonic();exact=[]
 G=[Z.transpose(h, (h+1)%3, (h+2)%3).reshape(d[h],-1) for h in range(3)]
 trials=list(it.product(range(14),(0.,.04,.15)))+[(-1,.3) for _ in range(9)]
 for step,(drop,eps)in enumerate(trials):
    if time.monotonic()-tt>95:break
    B=[np.delete(F0,drop,axis=1)for F0 in A]if drop>=0 else [rng.normal(size=(k,13))for k in d]
    if eps:B=[F0+eps*rng.normal(size=F0.shape)for F0 in B]
    err=[]
    for i in range(1550):
        for h in (0,1,2):
            a,b=(h+1)%3,(h+2)%3
            W=np.einsum('ir,jr->ijr',B[a],B[b]).reshape(d[a]*d[b],13)
            B[h]=np.linalg.lstsq(W,G[h].T,rcond=2e-13)[0].T
        if i%10==0 or i==1549:
            norm=np.linalg.norm(np.einsum('ir,jr,kr->ijk',*B)-Z)
            err.append(float(norm))
            if norm<1e-10:break
            if len(err)>20 and abs(norm-err[-8])<1e-13:break
        if i%40==0:
            norms=[np.linalg.norm(F0,axis=0).clip(1e-55)for F0 in B]
            g=(norms[0]*norms[1]*norms[2])**(1.0/3)
            B=[F0*(g/v)[None,:]for F0,v in zip(B,norms)]
    R.append(dict(drop=drop,eps=eps,it=i,error=err[-1],history=err))
    if err[-1]<best:
       best=err[-1]
       print('best',best,'drop',drop,'noise',eps,'iterations',i,'time',round(time.monotonic()-tt,1),flush=True)
       with Path(f'FMM-A1727-14to13-incumbent-{step}.json').open('x')as file:json.dump(dict(drop=drop,eps=eps,error=best,factors=[x.tolist()for x in B]),file)
    if err[-1]<1e-8:
       for j in range(13):
          for h in (0,1):
             z=B[h][np.argmax(abs(B[h][:,j])),j]
             B[h][:,j]/=z;B[2][:,j]*=z
       for m in (8,16,32,128,1000):
          C=[[{i:Q(float(v)).limit_denominator(m) for i,v in enumerate(B[h][:,j])if abs(v)>1e-9}for h in range(3)]for j in range(13)]
          if tensor(C)==Y:
             exact.append(dict(step=step,m=m,compact=[[list(t),str(v)]for t,v in Y.items()],
                 formula=[[[[i,str(v)]for i,v in W.items()]for W in A]for A in C]))
             break
       if exact:break
 with Path('FMM-A1727-reciprocal14-exact-rank13-multistart-result.json').open('x')as file:json.dump(dict(I=I,results=R,best=best,exact=exact),file,indent=2)
if __name__=='__main__':main()
