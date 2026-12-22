"""Look for a rank-seven commutator in each new 14-term exact reciprocal core."""
from pathlib import Path
import itertools as it,json,random
import numpy as np
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,mat_inv,rank_dense,mm
import fmm_a1237_portal_native_shears as mp
P=mp.P
def mcomb(F,L):return [[sum(x*M[i][j]for x,M in zip(F,L))%P for j in range(len(L[0]))]for i in range(len(L[0]))]
def main():
 G=json.loads(Path('FMM-A1734-two-plus-distinct-constructive-core-prescreen-result.json').read_text())['open']
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 R=[];rr=random.Random(1735)
 for A in G:
    I=A['I'];T,d=compact(tensor([S[i]for i in I]));assert d==(10,10,10)
    Z=[]
    for h in range(3):
       a,b=(h+1)%3,(h+2)%3
       L=[[[mp.pm(T.get(tuple(k if g==h else i if g==a else j for g in range(3)),0))for j in range(10)]for i in range(10)]for k in range(10)]
       best=0;found=None;t=0
       for r in range(24):
          ref=[rr.randint(-3,3)for _ in range(10)]
          N=mat_inv(mcomb(ref,L))
          if N is None:continue
          W=[mm(A,N)for A in L]
          for _ in range(26):
             f=[rr.randint(-3,3)for _ in range(10)];g=[rr.randint(-3,3)for _ in range(10)]
             X=mcomb(f,W);Y=mcomb(g,W)
             A0,B0=mm(X,Y),mm(Y,X);d0=rank_dense([[(x-y)%P for x,y in zip(u,v)]for u,v in zip(A0,B0)])
             t+=1
             if d0>best:best=d0;found=dict(ref=ref,f=f,g=g,rank=d0)
             if best>=7:break
          if best>=7:break
       h0=dict(h=h,tests=t,best=best,hit=found);Z.append(h0)
       if best>=7:
          def A(f):
             return M([[sum((Q(str(T.get(tuple(k if g==h else i if g==a else j for g in range(3)),0)))*f[k]for k in range(10)),Q(0))for j in range(10)]for i in range(10)])
          F=A(found['ref']);assert F.det();Y=A(found['f'])*F.inv();W=A(found['g'])*F.inv()
          z=(Y*W-W*Y).rank();assert z>=best
          h0['exact']=z;h0['det']=str(F.det())
          break
    print(I,[(z['h'],z['best'],z['tests'])for z in Z],flush=True)
    R.append(dict(I=I,axes=Z))
 with Path('FMM-A1735-new-10cubed-core-commutator-search-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
