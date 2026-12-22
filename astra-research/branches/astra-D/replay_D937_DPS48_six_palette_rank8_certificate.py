#!/usr/bin/env python3
"""Replay realized rational kernel certificates, separately from modular discovery."""
from pathlib import Path
import ast,hashlib,json,numpy as np
from itertools import product
from flint import fmpq, fmpq_mat
from scout_D935_DPS48_short_palette_kernel import prepare,S
def main():
 A,B,Den,P,G,I0,I1=prepare()
 checks=[]
 for a in range(3):
  b=(a+1)%3;c=(a+2)%3
  p=Path('verify-D935-DPS48-palette-kernel-axis-'+str(a)+'.json')
  D=json.loads(p.read_bytes());assert D['axis']==a and D['polynomial_annihilator_bidegree']==[2,2]
  L=[[S.from_dict({ast.literal_eval(m):fmpq(q) for dd in x for m,q in dd.items()})for x in r]for r in D['annihilators']]
  assert len(L)==8 and all(len(r)==16 for r in L)
  assert all(i+j<=2 and k+l<=2 for r in L for V in r for i,j,k,l in V.to_dict())
  z=[77,19,23,11]
  def at(F):return sum(q*fmpq(z[0])**i*fmpq(z[1])**j*fmpq(z[2])**k*fmpq(z[3])**l for (i,j,k,l),q in F.to_dict().items())
  cert=p.read_bytes()
  H,n=fmpq_mat(8,16,[at(V)for r in L for V in r]).rref();assert n==8
  col=[next(j for j in range(16)if H[i,j])for i in range(8)]
  U=[[S.from_dict({(*m,0,0):v for m,v in f.to_dict().items()})for f in r]for r in A[a]]
  V=[[S.from_dict({(0,0,*m):v for m,v in f.to_dict().items()})for f in r]for r in A[b]]
  cc=0
  for i0,j,k in product(range(8),range(4),range(4)):
   H0=[]
   for h in range(33):
    ww=sum((L[i0][4*i+l]*U[h][4*i+j]*V[h][4*k+l]for i,l in product(range(4),repeat=2)if L[i0][4*i+l]),S.constant(0))
    H0.append(ww if h==0 else -ww)
   for e in B[c]:
    f=sum((x*y for x,y in zip(H0,e)if x and y),S.constant(0))
    assert not f,(a,i0,j,k,cc)
    cc+=1
  assert cc==3200
  checks.append(dict(axis=a,kernel_source=p.name,sha256=hashlib.sha256(cert).hexdigest(),
     exact_annihilation_zero=cc,kernel_rank_at_point=z,rank=n,kernel_minor_cols=col))
 Q=[np.array([[f[0,0]for f in r]for r in X],object).reshape(33,4,4)for X in A]
 Q[0][1:]*=-1
 # Physical leg rows and columns: (i,l), (k,n), (m,j), as dictated by cyclic relabeling.
 M=np.einsum('hij,hkl,hmn->ilknmj',*Q).reshape(16,16,16)
 ranks=[];piv=[]
 for a in range(3):
  K=M.swapaxes(0,a).reshape(16,256)
  H,n=fmpq_mat(16,256,list(K.flat)).rref();ranks.append(n)
  piv.append([next(j for j in range(256)if H[i,j])for i in range(n)])
 assert ranks==[8]*3
 D=dict(checks=checks,basepoint_exact_residual_flattening_ranks=ranks,
    basepoint_minor_columns=piv,chart_sources=[(p,hashlib.sha256(Path(p).read_bytes()).hexdigest())for p in P],
    local_projector_numerator_coefficient_span_ranks=[len(q)for q in B],
    middle_palette_matching=[I0,I1],middle_palette_conjugator=[str(g)for g in G], regular=(1,1,1))
 st=json.dumps(D,indent=2)+'\n';p=Path('replay-D937-DPS48-six-palette-rank8-certificate.json');p.write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),ranks,[(d['axis'],d['rank'],d['exact_annihilation_zero'])for d in checks],flush=True)
if __name__=='__main__':main()
