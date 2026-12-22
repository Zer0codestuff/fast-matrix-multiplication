"""Recompute the bordered polynomial via 7x7 compressions, not a bordered determinant."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from flint import fmpq as Q,fmpq_mat as Mat
from fmm_a1527_exact_completion_coordinates import exact
def read(M):return Mat([[Q(v)for v in r]for r in M])
def fmt(M):return [[str(v)for v in r]for r in M.tolist()]
def project(w):
 k=next(i for i,v in enumerate(w)if v)
 return Mat([[Q(i==j) if j!=k else -w[i]/w[k] for j in range(len(w))]for i in range(len(w))if i!=k])
def main():
 H=exact();del H[(9,9,9)]
 D=json.loads(Path('FMM-A1646-exact-third-ray-bilinear-obstruction.json').read_text())
 R=[]
 for J in D:
  h=J['h'];a,b=(h+1)%3,(h+2)%3;n=8
  M=[Mat([[int(H.get(tuple((idx if r==h else i if r==a else j)for r in range(3)),0))for j in range(n)]for i in range(n)])for idx in range(9)]
  def con(f):return sum((a*m for a,m in zip(f,M)),Mat(n,n))
  N=con(J['f']);Z=[N.transpose().solve(m.transpose()).transpose()for m in M]
  W=Z if J['side']=='left' else [m.transpose()for m in Z]
  Nphys=Mat([[Q(i==j)for j in range(n)]for i in range(n)])if J['side']=='left' else N.transpose().inv()
  L=read(J['left']);E=read(J['right'])
  assert L.rank()==E.rank()==2
  for A in W:
     for i in range(2):
        l=Mat([L.tolist()[i]]);r=Mat([[E[j,i]]for j in range(8)])
        p=next(j for j in range(8)if l[0,j]);q=next(j for j in range(8)if r[j,0])
        x,y=l*A,A*r
        assert x==x[0,p]/l[0,p]*l and y==y[q,0]/r[q,0]*r
  merged=[]
  for S in J['tests']:
    A,B=[sum((x*m for x,m in zip(S[k],W)),Mat(n,n))for k in ('u','v')]
    K=A*B-B*A;assert K.rank()==6 and L*K==Mat(2,8) and K*E==Mat(8,2)
    EL=read(S['ell']);ER=read(S['R']);expected=read(S['form'])
    assert EL.det() and ER.det()
    for i,j in it.product(range(8),repeat=2):
       el=EL.tolist()[i];rv=[ER[k,j]for k in range(8)]
       elM=Mat([el]);rvM=Mat([[u]for u in rv]);d=(elM*rvM)[0,0]
       assert d
       Q0=project(rv);T=project(el).transpose()
       U=N0=(Q0*T).inv()
       a,b=[Q0*m*T*U for m in (A,B)]
       v=-(d**3)*(a*b-b*a).det()
       denom=sp.prod((L*rvM).entries()+(elM*E).entries())
       assert denom and (EL*expected*ER)[i,j]==v/denom
    merged+=expected.tolist()
  Q0=Mat(merged);rank=Q0.rank();assert rank==J['joint']
  zero=[i for i in range(2)if Mat(Q0.tolist()+[L.tolist()[i]]).rank()==rank]
  assert zero==J['kernel_forces'] and zero
  LP=L*Nphys
  def small(w):
     import math
     dl=math.lcm(*(int(z.denominator)for z in w))
     wl=[int(z*dl)for z in w];g=math.gcd(*wl);assert g
     v=[z//g for z in wl]
     return v if next(q for q in v if q)>0 else [-x for x in v]
  out=dict(h=h,mode=(h+(1 if J['side']=='left' else 2))%3,side=J['side'],forms=[small(w)for w in LP.tolist()],residual_rank=rank,normalized_kernel_forces=zero,
           compressions=64*len(J['tests']))
  print(out,flush=True);R.append(out)
 with Path('FMM-A1647-independent-double-ray-bilinear-replay.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
