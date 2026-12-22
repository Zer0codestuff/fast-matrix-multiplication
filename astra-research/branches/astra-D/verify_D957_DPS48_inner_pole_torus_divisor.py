#!/usr/bin/env python3
"""Prove or rule out a finite core at the one extra inner old-chart divisor."""
from pathlib import Path
import numpy as np,json,hashlib
from itertools import combinations
from flint import fmpq_poly
from verify_D873_DPS48_full_tangent import raw
from verify_D934_DPS48_six_palette_residual_support import make_poly,R,x,y

def main():
 P='verify-D881-DPS48-fixed-U-rational-surface.json'
 Y,order=make_poly(P);z=json.loads(Path(P).read_bytes());assert order==[1,2,0]
 T,ds,_=raw();U=T[:,0].reshape(48,4,4).astype(object)
 def subst(A):return sum(c*x**i*(1+x+y)**j for (i,j),c in A.to_dict().items())
 for p in range(Y.size):Y.flat[p]=subst(Y.flat[p])
 X,Z=Y[:,0],Y[:,1];D=subst(R.from_dict({tuple(k):q for k,q in z['denominator']}))
 def ord(A):return min((j for i,j in A.to_dict()),default=10**9)
 def lvl(A,n):
  O=A.to_dict();m=max((i for i,j in O if j==n),default=-1)
  return fmpq_poly([O.get((i,n),0)for i in range(m+1)])
 d=ord(D);assert d==1
 v=[];G=fmpq_poly()
 def strip(a):
  # x_old=-1 or x_old=-2 are simultaneous old poles outside this regular-torus divisor.
  for h in (fmpq_poly([1,1]),fmpq_poly([3,1])):
   while a%h==0:a//=h
  return a
 def tr(i,j,k):return sum(np.diag(U[i]@X[j]@Z[k]))
 for i,j in combinations(range(48),2):
  for a in range(3):
   h=[i]*3;k=[j]*3;h[a]=j;k[a]=i
   f=tr(*h)*tr(*k)
   w=ord(f)
   if w>=4*d:continue
   g=lvl(f,w);v0=G.gcd(strip(g))
   if v0!=G:
    G=v0
    v.append(dict(pair=[i,j],axis=a,negative_order=int(4*d-w),leading_numerator=list(map(str,g.coeffs())),remaining_gcd=list(map(str,G.coeffs()))))
   if G.degree()==0:break
  if G.degree()==0:break
 print('guard',lvl(D,d),'pole witnesses',v,'gcd',G,flush=True)
 O=dict(source=P,new_local_coordinate='old_y-old_x-1',formal_old_x_excluded=['-1','-3'],
     nonzero_denominator_lead=list(map(str,lvl(D,d).coeffs())),integer_trace_poles=v,all_expected_core_poles_have_gcd_one=G.degree()==0)
 f=Path('verify-D957-DPS48-inner-pole-torus-divisor.json')
 s=json.dumps(O,indent=2)+'\n';f.write_text(s);print(hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
