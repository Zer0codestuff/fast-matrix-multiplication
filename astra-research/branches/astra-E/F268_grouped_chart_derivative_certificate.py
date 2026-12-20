"""Proof ledger for actual derivative ranks of an exact joint grouped-A chart."""
from collections import defaultdict,Counter
from itertools import product,permutations
from flint import fmpq,nmod_mat
from F242_grouped_A_moving_exact_curves import prepare
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F175_r45_independent_receiver_atlas import p
import json,time,sys,hashlib
from pathlib import Path

def run(lift,cert):
   f0=Path(cert);J,q,T,D,G,ig,Sc,base,H,V,JC,size=prepare(lift,65521)
   A,B,C=D;n=len(T);N=n*(A+B+C);ds=A+B+C;off=B+C;prime=65521;mod=lambda w:rational_mod(w,prime)
   Z=[];R=[[[(i,mod(w))for i,w in enumerate(W.entries())if w]for W in U]for U in T];O=[0,A,A+B]
   for j,d0 in enumerate(q):
      for u,v in product(range(d0),repeat=2):
         h0={}
         for h,W in enumerate(R):
            k=(j-1)%3;q0=q[(j+1)%3]
            for a,x in W[j]:
               if a//q0==v:h0[ds*h+O[j]+u*q0+a%q0]=x
            for a,x in W[k]:
               if a%d0==u:h0[ds*h+O[k]+a//d0*d0+v]=-x
         Z.append(h0)
   for h,W in enumerate(R):
      for j in range(2):Z.append({**{ds*h+O[j]+a:x for a,x in W[j]},**{ds*h+O[2]+a:-x for a,x in W[2]}})
   for L0 in G:
      for i,j in permutations(L0,2):
         k=mod(Sc[j]/Sc[i]);Z.append({**{i*ds+O[1]+a:k*w%prime for a,w in R[j][1]},**{j*ds+O[2]+a:(-w)%prime for a,w in R[i][2]}})
   cut=len(Z);raw=f0.read_bytes();E=json.loads(raw);assert E['exact'] and not E['residuals']
   def full(X):
      out={}
      for i in range(n):
         g=ig[i]
         for j in range(A):
            if (w:=X.get(g*A+j,0)):out[i*ds+j]=mod(Sc[i]*w)
         for j in range(off):
            if (w:=X.get(size+i*off+j,0)):out[i*ds+A+j]=mod(w)
      return out
   fixed=json.loads((p/'F228-C411-FULL-SEVEN-PARAMETER-EXACT-CHART.json').read_text());Q=next(t for t in reversed(fixed['records'])if t['surfaces'])
   U=Q['surfaces'][0];D0={tuple(a):fmpq(w)for a,w in U['denominator']};P0=[{tuple(a):fmpq(w)for a,w in v}for v in U['numerators']]
   dirs=[]
   for ix,W in zip(E['axes'],E['derivatives'],strict=True):
      X={int(i):fmpq(w)for i,w in W};assert all(w for w in X.values())
      if ix<7:
         e=tuple(int(j==ix)for j in range(7));z=(0,)*7
         U0={size+j:v for j,P in enumerate(P0)if (v:=P.get(e,0)-D0.get(e,0)*P.get(z,0))}
         name=Q['ids'][ix]
      else:
         name=(161,177,182)[ix-7];U0={i:w for i,w in enumerate(H(name))if w}
      assert X==U0,(ix,name,len(X),len(U0))
      Z.append(full(X));dirs.append(name)
   L0=nmod_mat(N,len(Z),[U.get(i,0)%prime for i in range(N)for U in Z],prime);R0=pv(L0)
   assert sum(i<cut for i in R0)==276
   assert len(R0)==276+len(dirs)
   C0=nmod_mat(N,len(R0),[int(L0[i,j])for i in range(N)for j in R0],prime);r=pv(C0.transpose())
   from F207_reconstruct_exact_nonlinear_rank63_curves import rows0
   det=int(rows0(C0,r,prime).det());assert det
   out=dict(source=J['source'],cert=f0.name,cert_SHA=hashlib.sha256(raw).hexdigest(),
      coefficients=E['checked'],directions=dirs,full_derivative_rank=len(R0),grouped_derivative_rank=len(R0)-27,
      gauge_rank=276,grouped_gauge_rank=249,prime=prime,nonzero_minor_rows=r,nonzero_minor_cols=R0,det_mod=det,
      proof_scope='Exact chart coefficient proof and direction equality to known rational tangents; selected minor proves derivative lower. If all 10 chart directions, grouped exact tangent upper 259 gives smoothness, while full H upper286 gives local dimension286. No general rank lower.')
   (p/('F268-'+f0.stem+'-DERIVATIVE-CERTIFICATE.json')).write_text(json.dumps(out,indent=2)+'\n')
   print({a:b for a,b in out.items()if a not in ['nonzero_minor_rows','nonzero_minor_cols']},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
