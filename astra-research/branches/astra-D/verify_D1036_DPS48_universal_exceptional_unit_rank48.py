#!/usr/bin/env python3
"""Replay 48 exact products over Z[t,1/t,1/(t-1)] using only Z[t]."""
import json,hashlib
from pathlib import Path
from itertools import product
from flint import fmpz_poly

def main():
 P=Path('scout-D1035-DPS48-universal-exceptional-unit-tape.json');X=json.loads(P.read_text())
 Z=[];T=fmpz_poly([0,1]);U=T-1
 def parse(s):
   assert s and isinstance(s[0],int) and isinstance(s[1],int) and min(s[0],s[1])>=0
   A=fmpz_poly()
   for k,v in s[2]:
      assert type(k)==type(v)==int and k>=0
      A+=v*T**k
   return s[0],s[1],A
 for i,L in enumerate(X['slots']):
   assert L['slot']==i
   a,b,F=parse(L['localized_content'])
   C=[]
   for j,P0 in enumerate(L['primitive_coefficients']):
      B=[]
      for h in P0:
        u,v,N=parse(h)
        if j==0:u+=a;v+=b;N*=F
        B.append((u,v,N))
      assert len(B)==16 and any(z[2] for z in B)
      C.append(B)
   Z.append(C)
 assert len(Z)==48
 E=[(max(z[a][j][0]for z in Z for j in range(16)),max(z[a][j][1]for z in Z for j in range(16)))for a in range(3)]
 R=dict.fromkeys(product(range(16),repeat=3),fmpz_poly())
 n=0
 for L in Z:
   X0=[[ (j,N*T**(E[a][0]-u)*U**(E[a][1]-v))for j,(u,v,N)in enumerate(L[a])if N]for a in range(3)]
   for (j,F),(k,G),(l,H)in product(*X0):
      R[j,k,l]=R[j,k,l]+F*G*H;n+=1
 R0=T**sum(e[0]for e in E)*U**sum(e[1]for e in E)
 S={(4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3)}
 for k,Q in R.items():assert Q==(R0 if k in S else fmpz_poly()),(k,Q)
 # Independent finite specialization to Z[phi], phi^2=phi+1 and both t,t-1 units.
 def add(A,B):return A[0]+B[0],A[1]+B[1]
 def mul(A,B):
   a,b=A;c,d=B
   return a*c+b*d,a*d+b*c+b*d
 def pow(A,n):
   B=(1,0)
   for i in range(n):B=mul(B,A)
   return B
 O=[];X0=[]
 for L in Z:
   W=[]
   for P0 in L:
      V=[]
      for u,v,N in P0:
         z=(0,0)
         for c in reversed(N.coeffs()):z=add(mul(z,(0,1)),(int(c),0))
         V.append(mul(mul(z,pow((-1,1),u)),pow((0,1),v)))
      W.append(V)
   X0.append(W)
 R1=dict.fromkeys(product(range(16),repeat=3),(0,0))
 for A,B,C in X0:
   for j,k,l in product(range(16),repeat=3):
      R1[j,k,l]=add(R1[j,k,l],mul(mul(A[j],B[k]),C[l]))
 assert all(Q==((1,0)if k in S else(0,0))for k,Q in R1.items())
 O=dict(coefficient_ring='Z[t,t^-1,(t-1)^-1]',source_D1035_sha=hashlib.sha256(P.read_bytes()).hexdigest(),
     order='cyclic U,V,W; at [4i+j,4j+k,4k+i]',coefficient_encoding='[a,b,[p0,p1,...]] represents (sum p_i*t^i)/[t^a*(t-1)^b]',
     rank_upper=48,nonzero_summands_in_universal_ring=48,active_scalar_coefficients=sum(bool(q[2])for U in Z for V in U for q in V),
     common_axis_denominator_powers=E,all_brent_coefficients_checked=4096,accumulated_nonzero_monomial_products=n,
     slot_factors=[[[[a,b,[int(c)for c in N.coeffs()]]for a,b,N in M]for M in U]for U in Z])
 q=Path('verify-D1036-DPS48-universal-exceptional-unit-rank48.json');s=json.dumps(O,separators=(',',':'))+'\n';q.write_text(s)
 print(q,hashlib.sha256(s.encode()).hexdigest(),E,n,flush=True)
 O1=dict(coefficient_ring='Z[phi]/(phi^2-phi-1), real quadratic golden integers',
    terms=48,all_4096_exact=True,slot_factors=X0)
 q=Path('verify-D1036-DPS48-golden-integer-rank48.json');s=json.dumps(O1,separators=(',',':'))+'\n';q.write_text(s)
 print(q,hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
