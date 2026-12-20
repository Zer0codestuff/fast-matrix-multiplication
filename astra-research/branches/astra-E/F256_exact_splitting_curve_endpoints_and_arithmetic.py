"""Endpoint receiver solves, proportionality events and arithmetic on exact pair-splitting rational curves."""
from itertools import product,combinations
from collections import Counter
from pathlib import Path
import json,time,sys
from fractions import Fraction
from flint import fmpq,fmpq_poly,fmpq_mat,nmod_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F68_block_channel_transfer_scout import check_q
from F206_rational_pencil_arithmetic_optimizer import compute
from F217_global_isotropy_arithmetic_descent import shear
from F40_cross_group_rank_substitution import cols,rows,ys
from F04_materialize_grouped_outer import put
from compose_E20_exact_rectangular import pack
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def run(path,which):
   tt=time.perf_counter();J=json.loads(Path(path).read_text());q,V=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source']);T=unpack(q,V)
   dd=[q[j]*q[(j+1)%3]for j in range(3)];A,B,C=dd;n=len(T);off=B+C;dd0=n*A
   Q0=[]
   for j in range(3):
      a,b=[i for i in range(3)if i!=j];Goal=fmpq_mat(dd[a]*dd[b],dd[j])
      for i,k,l in product(*map(range,q)):
         s=(i*q[1]+k,k*q[2]+l,l*q[0]+i);Goal[s[a]*dd[b]+s[b],s[j]]=1
      Q0.append(Goal)
   def norm(L):
      f=fmpq_poly()
      for p in L:
         if p:f=f.gcd(p)if f else p
      assert f
      return [p//f for p in L]
   out=[];best=63
   for R in J['records']:
      if not R.get('exact')or (which>=0 and R['probe']!=which):continue
      D=fmpq_poly([fmpq(w)for w in R['denominator']]);P=[]
      for U in R['numerators']:
         L=[fmpq(0)]*(max([i for i,w in U]+[-1])+1)
         for i,w in U:L[i]=fmpq(w)
         P.append(fmpq_poly(L))
      V=[[P[A*i:A*(i+1)],P[dd0+off*i:dd0+off*i+B],P[dd0+off*i+B:dd0+off*(i+1)]]for i in range(n)]
      V1=[[norm(U)for U in W]for W in V]
      poles={p for p,w in D.roots()};roots=set(poles)|{fmpq(a)for a in ('-3','-2','-1','-1/2','0','1/2','1','2','3')}
      seen=set()
      for w in P:
         if not w:continue
         k=w.gcd(D);a=w//k;b=D//k
         for i in (-1,0,1):
            z=a-i*b
            if z and z.degree()>0 and str(z)not in seen:
               seen.add(str(z));roots.update(u for u,k in z.roots())
      hist=Counter();rcores=[];S=[];arith_best=None
      def emit(L,name):
         R0=[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(V)if w}for V in Q))for Q in L if all(any(X)for X in Q)]
         q0,A0=pack(q,R0);assert check_q(q0,unpack(q0,A0));return len(A0),put(p/name,q0,len(A0),iter(A0))
      # t==infinity: each primitive affine line component is evaluated in its projective degree.
      for z in [None]+sorted(roots):
         if z is None or not D(z):
            L=[]
            for U in V1:
               if z is None:
                  L.append([[p[max(f.degree()for f in Z)]for p in Z]for Z in U])
               else:L.append([[p(z)for p in Z]for Z in U])
            for j in range(3):
               a,b=[i for i in range(3)if i!=j]
               H=fmpq_mat([[U[a][x]*U[b][y]for U in L]for x,y in product(range(dd[a]),range(dd[b]))])
               ix=ys(H);F=cols(H,ix);iy=ys(F.transpose());W=rows(F,iy).inv()*rows(Q0[j],iy)
               if F*W!=Q0[j]:
                  rcores.append(dict(parameter='infinity' if z is None else str(z),leg=j,dyad_rank=len(ix),consistent=False));continue
               V0=[]
               for v,i in enumerate(ix):
                  U=L[i][:];U[j]=W.tolist()[v];V0.append(U)
               r0=sum(all(any(x)for x in U)for U in V0);rcores.append(dict(parameter='infinity' if z is None else str(z),leg=j,dyad_rank=len(ix),consistent=True,products=r0))
               if r0<best:
                  name=f'3x3x9_m{r0}_Q_F256-split-curve-boundary.txt.gz';n1,h=emit(V0,name);assert n1==r0
                  best=r0;rcores[-1].update(archive=name,raw_sha=h);print('physical',rcores[-1],flush=True)
            continue
         v=D(z);L=[[[p(z)/v for p in F]for F in U]for U in V]
         Q=shear(shear(L,q,2,0,6,-1),q,2,1,4,-1)
         rr=sum(all(any(x)for x in U)for U in Q)
         if rr<best:
            name=f'3x3x9_m{rr}_Q_F256-regular-drop.txt.gz';r0,s=emit(Q,name);assert r0==rr;best=rr
         ledger,ad,ns=compute(*zip(*Q));key=(sum(ledger),ledger)
         if arith_best is None or key<arith_best:
            arith_best=key;info=dict(param=str(z),operations=ledger,naive=ad,scales=ns)
            if info['param']!='0':
               name=f'3x3x9_m63_Q_F256-split-curve-p{R["probe"]}-{ledger[0]}-{ledger[1]}.txt.gz';r0,h=emit(Q,name);assert r0==63;info.update(archive=name,raw_sha=h)
            S.append(info)
      rec=dict(probe=R['probe'],poles=list(map(str,sorted(poles))),coordinate_breakpoints=len(roots),boundary_solves=rcores,best_reg_arith=arith_best,improvements=S);out.append(rec)
      (p/'F256-SPLIT-CURVE-ENDPOINTS-AND-ARITHMETIC.json').write_text(json.dumps(dict(records=out,best_physical_rank=best,seconds=time.perf_counter()-tt,scope='All rational poles, infinity, and all rational individual coefficient zero/unit breakpoints of each displayed curve. Receiver solves for primitive projective lines before specialized dyad contraction. Finite per-curve contraction model, not global.'),indent=2)+chr(10));print({k:v if k not in ('boundary_solves','improvements')else len(v)for k,v in rec.items()},time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else -1)
