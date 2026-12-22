"""Smallest rationally enlarged two-plus subtotals: numerical discovery and exact validation.
Never interprets a finite numerical residual as a lower bound."""
from pathlib import Path
import itertools as it,json,time
from fractions import Fraction as Q
import numpy as np
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
def rankfit(I,S,rr,trials):
 F=[S[i]for i in I];T=tensor(F);Y,d=compact(T);P=marginal_pivots(T)
 A=[np.array([[float(F[k][h].get(i,0))for k in range(len(F))]for i in P[h]])for h in range(3)]
 Z=np.zeros(d)
 for I,z in Y.items():Z[I]=float(z)
 assert np.linalg.norm(np.einsum('ir,jr,kr->ijk',*A)-Z)<1e-10
 R=[];H=(float('inf'),None,None);solutions=[]
 d0=len(F)-1
 for style in (0,1):
    if style:
       C=[]
       for h in range(3):
          D,U,_=np.linalg.svd(Z.transpose(h,(h+1)%3,(h+2)%3).reshape(d[h],-1),full_matrices=False)
          C.append((D/U**.45).T)
       Z0=np.einsum('ai,bj,ck,ijk->abc',*C,Z)
       V=[c@a for c,a in zip(C,A)]
       N=[np.linalg.inv(c)for c in C]
    else:Z0=Z;V=A;N=[np.eye(k)for k in d]
    W=[Z0.transpose(h,(h+1)%3,(h+2)%3).reshape(d[h],-1)for h in range(3)]
    for drop in range(d0+1):
       noise=rr.choice([0,.01,.04,.12])
       B=[np.delete(M,drop,axis=1)for M in V]
       if noise:B=[M+noise*rr.normal(size=M.shape)for M in B]
       e=[]
       for m in range(850):
          for h in range(3):
             a,b=(h+1)%3,(h+2)%3
             K=np.einsum('ir,jr->ijr',B[a],B[b]).reshape(d[a]*d[b],d0)
             B[h]=np.linalg.lstsq(K,W[h].T,rcond=2e-13)[0].T
          if m%10==0 or m==849:
             norm=np.linalg.norm(np.einsum('ir,jr,kr->ijk',*B)-Z0);e.append(float(norm))
             if norm<1e-9 or (len(e)>25 and abs(norm-e[-13])<1e-12):break
          if m%50==0:
             n=[np.linalg.norm(M,axis=0).clip(1e-90)for M in B];g=(n[0]*n[1]*n[2])**(1.0/3)
             B=[M*(g/v)[None,:]for M,v in zip(B,n)]
       C=[M@X for M,X in zip(N,B)]
       for j in range(d0):
          for h in (0,1):
             z=C[h][np.argmax(abs(C[h][:,j])),j]
             if not z:continue
             C[h][:,j]/=z;C[2][:,j]*=z
       norm=float(np.linalg.norm(np.einsum('ir,jr,kr->ijk',*C)-Z))
       if norm<H[0]:H=(norm,(style,drop,noise),[X.tolist()for X in C])
       R.append(dict(style=style,drop=drop,noise=float(noise),error=norm))
       if norm<1e-7:
          for k in (8,16,64,256,1024,32768):
             Q0=[[{i:Q(float(v)).limit_denominator(k) for i,v in enumerate(C[h][:,j])if abs(v)>1e-10}for h in range(3)]for j in range(d0)]
             if tensor(Q0)==Y:
                solutions.append(dict(den=k,formula=[[[[i,str(z)]for i,z in U.items()]for U in X]for X in Q0],pivots=P));break
       if solutions:break
    if solutions:break
 return dict(shape=d,trial=R,best=H[0],settings=H[1],factors=H[2],solutions=solutions)
def main():
 start=time.monotonic();rr=np.random.default_rng(1745)
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 L=json.loads(Path('FMM-A1732-reciprocal-seed-fast-two-plus-peels-result.json').read_text())['peels']
 D=[]
 for I,Z,_ in sorted(L,key=lambda w:(len(w[0]),w[0])):
    if len(I)not in (11,12,13):continue
    V=rankfit(I,S,rr,22);print(I,'best',V['best'],'exact',bool(V['solutions']),'time',round(time.monotonic()-start,1),flush=True)
    D.append(dict(I=I,**V))
    if V['solutions']or time.monotonic()-start>110:break
 with Path('FMM-A1745-rank10_11_12-constructive-multistart-result.json').open('x')as file:json.dump(D,file,indent=2)
if __name__=='__main__':main()
