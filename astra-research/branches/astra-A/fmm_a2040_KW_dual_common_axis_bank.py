"""Exact simultaneous rank-one extraction from one shared-h matrix bank
and conic reduction in another, preserving both opposing line spaces.
"""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations,product
from fractions import Fraction as Q
import hashlib,json
from fmm_a2039_KW_rational_conic_reduction import load,mul,plus,ratio,intersection,rank1_factor
from fmm_a1237_portal_native_shears import ray,brent,dump_tape
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1245_portal_jet_rank_cleanup import tensor

def decompose(A,B,H,d,e,scale,bank_weight):
 # In basis A_k, B_k fixed and normalized matrix diag are H[k].
 # Subtract scale * d e^T. Coordinate det update guarantees defect one.
 n=len(H)
 M=[{j:(H[i]if i==j else 0)-scale*d[i]*e[j]for j in range(n)if (H[i]if i==j else 0)-scale*d[i]*e[j]}for i in range(n)]
 E={};U=[]
 for i,row in enumerate(M):
  v=row.copy()
  for j,(z,t)in sorted(E.items(),reverse=True):
   if j in v:
    w=v[j]/z[j]
    v=plus(v,z,-w)
  if v:
   p=max(v);E[p]=v,len(U);U.append(row)
 assert len(U)==n-1
 L=[{}for _ in range(n-1)];R=[{}for _ in range(n-1)]
 for i,row in enumerate(M):
  if not row:continue
  C=coordinate_target(U,row)
  if C is None:
   # This should only arise for an internal coding error.
   raise AssertionError
  for k,x in C.items():L[k]=plus(L[k],A[i],x)
 for k,row in enumerate(U):
  for i,s in row.items():R[k]=plus(R[k],B[i],s)
 return [(u,v,bank_weight)for u,v in zip(L,R)]

def main():
 O=[]
 for p,F in load():
  D=Counter()
  for h in range(3):
   a,b=(h+1)%3,(h+2)%3;V=defaultdict(list)
   for i,x in enumerate(F):V[ray(x[h])].append(i)
   banks=list(V.values())
   for I in banks:
    for i,j in combinations(I,2):
     aa=[F[i][a],F[j][a]];bb=[F[i][b],F[j][b]]
     assert ray(aa[0])!=ray(aa[1])and ray(bb[0])!=ray(bb[1])
     w=F[i][h];beta=ratio(F[j][h],w)
     for J in banks:
      G=[k for k in J if k not in (i,j)]
      if not G:continue
      A=[F[k][a]for k in G];B=[F[k][b]for k in G]
      ca=intersection(aa,A)
      if not ca:continue
      D['A hit']+=1
      cb=intersection(bb,B)
      if not cb:continue
      D['A/B hit']+=1
      H0=F[G[0]][h];H=[ratio(F[k][h],H0)for k in G]
      for ua,vb in product(ca,cb):
       X=plus(mul(ua[0],aa[0]),aa[1],ua[1])
       Y=plus(mul(vb[0],bb[0]),bb[1],vb[1])
       D0=coordinate_target(A,X);E0=coordinate_target(B,Y);assert D0 and E0
       d=[D0.get(k,0)for k in range(len(G))];e=[E0.get(k,0)for k in range(len(G))]
       inner=sum(d[k]*e[k]/H[k]for k in range(len(G)))
       delta=ua[0]*vb[0]+ua[1]*vb[1]/beta
       if not inner or not delta:continue
       D['both bilinear pairings']+=1
       scale=1/inner; gamma=-1/delta
       u,v=rank1_factor([[gamma*ua[r]*vb[s]+(1 if r==s==0 else beta if r==s==1 else 0)for s in range(2)]for r in range(2)],aa,bb)
       out=[F[k]for k in range(len(F))if k not in {i,j,*G}]
       def pack(u,v,w):
        t=[None]*3;t[a]=u;t[b]=v;t[h]=w;return t
       out.extend(pack(u,v,w)for u,v,w in decompose(A,B,H,d,e,scale,H0))
       out.extend([pack(u,v,w),pack(X,Y,plus(mul(scale,H0),w,-gamma))])
       out=[t for t in out if all(t)]
       assert len(out)<=152 and tensor(out)==tensor(F) and brent(out)==6**6
       name=f'FMM-A2040-KW-dual-common-axis-r{len(out)}-EXACT.json'
       dump_tape(name,out,{'from':p,'I':[i,j],'G':G,'h':h,'checked':46656})
       print('EXACT',name,hashlib.sha256(Path(name).read_bytes()).hexdigest(),flush=True)
       return
  O.append(dict(source=p,counts=D));print(O[-1],flush=True)
 with Path('FMM-A2040-KW-dual-common-axis-result.json').open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
