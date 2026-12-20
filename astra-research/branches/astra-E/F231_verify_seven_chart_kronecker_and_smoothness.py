"""Independent integer Kronecker encoding replay of exact seven-dimensional chart."""
from collections import defaultdict,Counter
from itertools import product
from pathlib import Path
from math import prod
from fractions import Fraction
import json,time,sys,hashlib
from flint import fmpz_poly,fmpq
from F199_fixed_A_higher_order_lift import prepare
from F40_cross_group_rank_substitution import cols
from F175_r45_independent_receiver_atlas import p

def run(lift,artifact):
  t0=time.perf_counter();J,T,d,I,VV,S,gg=prepare(lift,65521)
  F=json.loads(Path(artifact).read_text());Z=F['records'][-1];assert Z['ids']==S and len(S)==7;U=Z['surfaces'][0]
  q=tuple(J['shape']);A,B,C=d;n=len(T);off=B+C;assert len(U['numerators'])==n*off
  D0={tuple(a):int(w) for a,w in U['denominator']};Ps=[{tuple(a):int(w)for a,w in Q}for Q in U['numerators']]
  # Independent low degree injection into Z[t]. The radix in each coordinate is
  # strictly larger than its degree after multiplying any two stored polynomials.
  caps=[max([max((k[i]for k in L),default=0)for L in Ps]+[max(k[i]for k in D0)])for i in range(7)]
  rad=[2*d+1 for d in caps];stride=[prod(rad[:i])for i in range(7)]
  enc={};table=[]
  def code(L):
     key=tuple(sorted(L.items()))
     if key not in enc:
        enc[key]=len(table);D={sum(a*b for a,b in zip(k,stride,strict=True)):w for k,w in key}
        f=[0]*(max(D,default=-1)+1)
        for k,w in D.items():f[k]=w
        table.append(fmpz_poly(f))
     return enc[key]
  idx=list(map(code,Ps))
  Den=table[code(D0)];expect=Den*Den
  cache={};S0={};pairs=0
  for t,U0 in enumerate(T):
     Va=U0[0].entries();Z=[(i,int(x))for i,x in enumerate(Va)if x];assert all(x.denominator==1 for x in Va)
     Y=[(i,idx[t*off+i])for i in range(B)if Ps[t*off+i]]
     X=[(i,idx[t*off+B+i])for i in range(C)if Ps[t*off+B+i]]
     for (i,u),(j,x),(k,y) in product(Z,Y,X):
        s=(i,j,k);key=(min(x,y),max(x,y))
        if key not in cache:cache[key]=table[x]*table[y]
        S0[s]=S0.get(s,fmpz_poly())+u*cache[key];pairs+=1
  goal={(i*q[1]+j,j*q[2]+k,k*q[0]+i):expect for i,j,k in product(*map(range,q))}
  assert {k:w for k,w in S0.items()if w}==goal
  o=(0,)*7;assert D0[o]==1
  base=[int(w)for W in T for A0 in W[1:]for w in A0.entries()];assert [P.get(o,0)for P in Ps]==base
  for j,i in enumerate(S):
     e=tuple(int(k==j)for k in range(7));z=D0.get(e,0)
     assert [P.get(e,0)-z*P.get(o,0)for P in Ps]==cols(VV,[i]).entries()
  assert gg==197 and VV.ncols()==204
  W=dict(source=J['source'],fixed_A_tangent_dimension=VV.ncols(),gauge_image_rank=gg,independent_transverse_directions=S,
         phi_derivative_rank=204,local_dimension=204,smooth_over='Q',products=63,encoded_tensor_dimension=prod(rad),
         radices=rad,source_tensor_positions=A*B*C,touched_polynomial_positions=len(S0),integer_convolutions=len(cache),
         trilinear_contributions=pairs,chart_raw_SHA=hashlib.sha256(Path(artifact).read_bytes()).hexdigest(),
         seconds=time.perf_counter()-t0,scope='Independent mixed-radix injection for integer polynomial coefficient identity. Tangent dimension and gauge/transverse rank checked separately. Smoothness supported only for the fixed-first-leg affine space at the pinned c411 point.')
  (p/'F231-C411-SEVEN-PARAMETER-INDEPENDENT-VERIFICATION.json').write_text(json.dumps(W,indent=2)+chr(10));print(W,flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
