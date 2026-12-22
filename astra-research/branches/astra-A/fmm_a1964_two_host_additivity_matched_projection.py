"""A1964. Search matched reductions of each rank 12 or rank 10 host.
External side untouched; only independent killed slices count."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1957_isolated_nine_C_factor_locus import packets
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,koszul

def rays(n):
 for v in it.product((0,1,-1),repeat=n):
  if next((x for x in v if x),0)==1:yield v
def projections(n):
 def complement(K):
  U=sp.Matrix(K).nullspace()
  return tuple(tuple(z)for z in [a.T.tolist()[0]for a in U])
 # deleting one primal direction
 for v in rays(n):yield complement([v])
 # complete 2-plane dual stencil for n<=4, bounded near-coordinate stencil otherwise
 W=list(rays(n))
 if n>5:W=[v for v in W if sum(bool(z)for z in v)<=2]
 elif n==5:W=[v for v in W if sum(bool(z)for z in v)<=3]
 R=set()
 for u,v in it.combinations(W,2):
  if len(R)>2000:break
  A=sp.Matrix([u,v]);B=tuple(map(tuple,A.rref()[0].tolist()))
  if B not in R:
   R.add(B);yield B
def project(T,h,B):
 R={}
 for x,q in T.items():
  for j,u in enumerate(B):
   if not u[x[h]]:continue
   k=list(x);k[h]=j;k=tuple(k);R[k]=R.get(k,0)+q*u[x[h]]
 return {k:z for k,z in R.items()if z}
def widths(T,d):
 R=[]
 for h in range(3):
  C={}
  for k,v in T.items():C.setdefault((k[(h+1)%3],k[(h+2)%3]),[Q(0)]*d[h])[k[h]]=Q(str(v))
  R.append(M(list(C.values())).rank())
 return R
def main():
 P=list(packets());R=[]
 for idx in (0,3):
  X,S,G,W,B,U=P[idx]
  F0=[S[i]for J in W for i in J]+[S[i]for i in X['I']]
  F1=[f for t in U for f in t if all(f)]
  for F,r in ((F0,12),(F1,10)):
   T,d=compact(tensor(F));V=[];stat={}
   for h in sorted(range(3),key=lambda j:d[j]):
    if d[h]>6:continue # prioritize paired short-axis contractions only
    tries=look=0
    for A in projections(d[h]):
     tries+=1
     Y=project(T,h,A);e=widths(Y,[d[i]if i!=h else len(A)for i in range(3)])
     k=max(d[i]-e[i]for i in range(3)if i!=h);cap=r-k
     if not k or cap>max(e)+2:continue
     look+=1
     if cap==max(e):
      V.append(dict(axis=h,dual=[list(map(str,f))for f in A],shape=e,killed=k,rank=cap,proof='flattening'))
     else:
      Y,f=compact(Y);assert tuple(e)==f
      for a in range(3):
       for p in (1,2):
        if p>=e[a]:continue
        z=q=koszul(Y,e,a,p)
        if z[0]==cap:
         V.append(dict(axis=h,dual=[list(map(str,f))for f in A],shape=e,killed=k,rank=cap,proof=['Koszul',a,p,*z]))
         break
       if V:break
     if V:break
    stat[h]=[tries,look]
    if V:break
   print(X['I'],r,d,stat,V,flush=True)
   R.append(dict(I=X['I'],r=r,d=d,stats=stat,witness=V))
 with Path('FMM-A1964-two-host-rank-matched-projections-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
