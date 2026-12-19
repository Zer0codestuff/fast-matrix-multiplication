"""General even-size pressure atlas backed by uniform P4 chart; rational certificates."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json,sys
import numpy as np
from scipy.sparse.linalg import eigs
from scipy.optimize import brentq
from flint import arb,fmpq,ctx
from F90_bounded_lattice_paired_pressure import graph
p=Path(__file__).parent
ctx.prec=220

def calc(n,K):
   R=(n**3+9*n*n+17*n+12)//3;d0=n//2;C=3*(d0*d0-d0-1);m0=d0*d0-d0-1;S,I,P,A,m=graph(K,(m0,m0,m0));d=R-2*m;assert d.min()>0
   def ev(t,w=False):
      x=2**(t/3);y=n**t;B=A.multiply((x/(y-d))[:,None]).tocsr()
      if len(S)<=25:
         r,U=np.linalg.eig(B.toarray());j=np.argmax(r.real);r=r[j];u=U[:,j].real
      else:
         r,U=eigs(B,1,which='LR',v0=np.ones(len(S)),tol=1e-12,maxiter=30000);r=r[0];u=U[:,0].real
      if w:
        u*=np.sign(u[0]);assert np.min(u)>0;return u
      return r.real-1
   val=brentq(ev,np.log(max(d)+.01)/np.log(n),3,xtol=6e-15);u=ev(val,True);u=[int(round(v/min(u)*10**17))for v in u];assert min(u)>0
   L=[sum(v*u[I[q]]for q,v in P[h][0].items())for h in S];base=10**14
   def ok(x):
      t=arb(fmpq(x,base));z=Q(str((arb(2)**(t/3)).upper().fmpq()));w=Q(str((arb(n)**t).lower().fmpq()));a=w.numerator*z.denominator;b=w.denominator*z.denominator;c=w.denominator*z.numerator
      return all((a-int(w0)*b)*v>=c*g for v,w0,g in zip(u,d,L,strict=True)),(w,z)
   x=int(round(val*base));lo,hi=x-200000,x+200000;assert not ok(lo)[0] and ok(hi)[0]
   while hi-lo>1:
      q=(hi+lo)//2
      if ok(q)[0]:hi=q
      else:lo=q
   assert ok(hi)[0]; w,z=ok(hi)[1]
   T=[dict(type=h,menu=P[h][1],paired_count=int(m[j]),next=[[q,n]for q,n in P[h][0].items()],weight=str(u[j]))for j,h in enumerate(S)]
   return dict(N=n,rank=R,levels=K,state_count=len(S),middle_color=[m0]*3,omega_certified=f'{hi}/{base}',omega_display=hi/base,twopow_upper=str(z),npow_lower=str(w),states=T)

def run(n,Ks):
 C=[]
 for K in Ks:
    J=calc(n,K);C.append(J);print({a:b for a,b in J.items()if a not in ('states','twopow_upper','npow_lower')},flush=True)
    (p/f'F91-LITA-{n}-UNIFORM-BALANCED-PRESSURE.json').write_text(json.dumps(C,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),list(map(int,sys.argv[2:])))
