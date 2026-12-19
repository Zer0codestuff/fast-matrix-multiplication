"""Statewise choose middle versus endpoints in the uniform even LITA P4 atlas."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import math,json,sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigs
from scipy.optimize import brentq
from flint import arb,fmpq,ctx
from F90_bounded_lattice_paired_pressure import increment
p=Path(__file__).parent
ctx.prec=220

def run(n,Ks):
 J=json.loads((p/f'F91-LITA-{n}-UNIFORM-BALANCED-PRESSURE.json').read_text());Z=[]
 for U in J:
  K=U['levels']
  if K not in Ks:continue
  R=U['rank'];A=U['states'];L=len(A);groups=U['middle_color'];S=[tuple(v['type'])for v in A];I={x:i for i,x in enumerate(S)};source=[tuple(tuple(z)for z in v['menu'])for v in A];F=[tuple(I.get(increment((0,*s),j),-1)for j in range(3))for s in S];assert L==len(I)
  old=source[:];foo=np.array([float(v['weight'])for v in A]);history=[]
  def build(Z):
    m=[];Ais=[];Ajs=[];Vs=[];CT=[]
    for i,(D,V) in enumerate(zip(source,Z,strict=True)):
      T=Counter()
      for j,(d,v) in enumerate(zip(D,V,strict=True)):
        for k in d:pass # no reservation; irreducibility checked by positive final Perron vector
        for k in v:T[F[i][k]]+=groups[j]
      assert T and all(k>=0 for k in T);C=sum(T.values());m.append(C);CT.append(T)
      for k,c in T.items():Ais.append(i);Ajs.append(k);Vs.append(c)
    return np.array(m),csr_matrix((Vs,(Ais,Ajs)),shape=(L,L)),CT
  def solve(Z):
    m,B,T=build(Z);C=R-2*m;assert C.min()>0
    def fn(t,w=False):
      x=2**(t/3);y=n**t;P0=B.multiply((x/(y-C))[:,None]).tocsr()
      if L<=25:
         r,U=np.linalg.eig(P0.toarray());j=np.argmax(r.real);r=r[j];u=U[:,j].real
      else:
         r,U=eigs(P0,1,which='LR',v0=foo,tol=1e-12,maxiter=30000);r=r[0];u=U[:,0].real
      if w:
        u*=np.sign(u[0]);assert np.min(u)>0;return u
      return r.real-1
    o=brentq(fn,np.log(max(C)+0.01)/np.log(n),3,xtol=6e-15);return o,fn(o,True),m,T
  for rep in range(100):
    t,u,m,T=solve(old);foo=u/min(u);x=2**(t/3);B=[];cnt=0
    for i,V in enumerate(old):
       v=[];Q0=[2*foo[i]-x*foo[k]if k>=0 else -math.inf for k in F[i]]
       for j,U0 in enumerate(V):
          C=tuple(k for k in range(3)if k!=j and Q0[k]>0);D=(j,)if Q0[j]>0 else ();s=sum(Q0[k]for k in U0);a=sum(Q0[k]for k in C);b=sum(Q0[k]for k in D)
          W=(C if a>=b else D)if max(a,b)-s>1e-10*foo[i] else U0;v.append(W);cnt+=W!=U0
       B.append(tuple(v))
    history.append(dict(round=rep,omega=t,changed_actions=cnt));print(n,K,history[-1],flush=True)
    if not cnt:break
    old=B
  else:raise RuntimeError('policy iteration failed')
  w=[int(round(v*10**17))for v in foo];assert min(w)>0
  L1=[sum(v*w[j]for j,v in T0.items())for T0 in T];base=10**14;xq=int(round(t*base));lo,hi=xq-200000,xq+200000
  def ok(x):
     q=arb(fmpq(x,base));z=Q(str((arb(2)**(q/3)).upper().fmpq()));v=Q(str((arb(n)**q).lower().fmpq()));a=v.numerator*z.denominator;b=v.denominator*z.denominator;c=v.denominator*z.numerator
     return all((a-(R-2*int(z0))*b)*u0>=c*g for u0,z0,g in zip(w,m,L1,strict=True)),(v,z)
  assert not ok(lo)[0] and ok(hi)[0]
  while hi-lo>1:
    x=(hi+lo)//2
    if ok(x)[0]:hi=x
    else:lo=x
  assert ok(hi)[0];v,z=ok(hi)[1]
  D=dict(N=n,rank=R,levels=K,state_count=L,stock=U['omega_display'],omega_certified=f'{hi}/{base}',omega_display=hi/base,twopow_upper=str(z),npow_lower=str(v),middle_color=groups,history=history,states=[dict(type=h,active_menu=old[i],weight=str(w[i]),paired_count=int(m[i]),next=[[S[j],k]for j,k in T[i].items()])for i,h in enumerate(S)])
  Z.append(D);(p/f'F94-LITA-{n}-P4-EXACT-POLICY-ITERATION.json').write_text(json.dumps(Z,indent=2)+'\n');print({k:v for k,v in D.items()if k not in ('states','twopow_upper','npow_lower','history')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),set(map(int,sys.argv[2:])))
