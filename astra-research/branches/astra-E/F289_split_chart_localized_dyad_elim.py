"""Find an exact localized unit-pivot full-column witness for the three rank-63 dyad maps."""
from itertools import product
from collections import defaultdict,Counter
from pathlib import Path
import json,time,sys
from flint import fmpq,fmpq_mpoly_ctx
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def run(path,seconds):
   tt=time.perf_counter();J=json.loads(Path(path).read_text());assert J['exact'];dim=len(J['axes'])
   if J['source'].endswith('.txt.gz'):
      from F258_stock_arithmetic_exact_beam import get
      from compose_E20_exact_rectangular import pack
      from fractions import Fraction
      q,T=get(J['source'])
      Q,Z=pack(q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(a)if w}for a in U))for U in T]);T=unpack(Q,Z)
   else:q,V=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source']);T=unpack(q,V)
   xnames=tuple(f'x{i+1}'for i in range(dim));ctx=fmpq_mpoly_ctx.get(xnames)
   w0=ctx.constant(1);zero=ctx.constant(0)
   cv=lambda L:ctx.from_dict({tuple(k):fmpq(w)for k,w in L})
   DEN=[cv(L)for L in J['denominators']]
   stats={};factors=[];fp={}
   for H in DEN:
      if str(H) in stats:continue
      E={}
      for f,k in H.factor()[1]:
         f=f/f.to_dict()[(0,)*dim]
         if str(f) not in fp:fp[str(f)]=len(factors);factors.append(f)
         E[fp[str(f)]]=int(k)
      stats[str(H)]=E
   powers=[[w0,a]for a in factors];zeros=(0,)*len(factors)
   def attach(a,e):
      for j,k in enumerate(e):
        assert k>=0
        while len(powers[j])<=k:powers[j].append(powers[j][-1]*factors[j])
        if k:a*=powers[j][k]
      return a
   def normalize(a,e):
      if not a:return None
      b=list(e)
      for j,f in enumerate(factors):
         while not a.is_constant():
            q,r=divmod(a,f)
            if r:break
            a=q;b[j]+=1
      return a,tuple(b)
   def leftmul(a,b):
      if a is None or b is None:return None
      f,e=a;g,h=b
      # Normal forms have no common localization factors; UFD product retains this.
      return f*g,tuple(i+j for i,j in zip(e,h,strict=True))
   def minus(a,b):
      if b is None:return a
      if a is None:return -b[0],b[1]
      f,e=a;g,h=b;s=tuple(min(i,j)for i,j in zip(e,h,strict=True))
      return normalize(attach(f,[i-j for i,j in zip(e,s,strict=True)])-attach(g,[i-j for i,j in zip(h,s,strict=True)]),s)
   def coeff(inv,for_real=True):
      assert inv is not None and inv[0].is_constant()
      return inv[0].to_dict()[(0,)*dim]
   def canon(Q):
      return tuple(tuple((tuple(map(int,e)),str(w))for e,w in f.to_dict().items())for f in Q)
   P=[normalize(cv(a),tuple(-stats[str(d)].get(j,0)for j in range(len(factors))))for a,d in zip(J['numerators'],DEN,strict=True)]
   A=q[0]*q[1];B=q[1]*q[2];C=q[2]*q[0];off=B+C
   G={};gi=[]
   for U in T:
      R=U[0].entries();s=next(w for w in R if w);Y=tuple(w/s for w in R)
      gi.append(G.setdefault(Y,len(G)))
   S0=A*len(G);assert len(P)==S0+len(T)*off
   out=[]
   for axes in [(0,1),(0,2),(1,2)]:
      M=defaultdict(dict)
      for k,T0 in enumerate(T):
         Z=[P[gi[k]*A:(gi[k]+1)*A],P[S0+k*off:S0+k*off+B],P[S0+k*off+B:S0+(k+1)*off]]
         X=[(i,x)for i,x in enumerate(Z[axes[0]])if x is not None];Y=[(i,y)for i,y in enumerate(Z[axes[1]])if y is not None]
         for (i,u),(j,v) in product(X,Y):M[i,j][k]=leftmul(u,v)
      cnt=Counter();record=[];tm=time.perf_counter()
      while time.perf_counter()-tm<seconds:
         counts=Counter(j for row in M.values()for j in row)
         winner=None
         for i,U in M.items():
           for j,v in U.items():
              if not v[0].is_constant():continue
              cost=(len(U)-1)*(counts[j]-1)
              val=(cost,len(U),counts[j],i,j)
              if winner is None or val<winner[0]:winner=(val,i,j,v)
         if winner is None:break
         _,i,j,W=winner;L=M.pop(i);del L[j]
         c=coeff(W);win=(ctx.constant(1/c),tuple(-a for a in W[1]));record.append(dict(row=i,column=j,value=str(c),unit_factor_powers=W[1]))
         rx=[]
         for h,R0 in M.items():
            f=R0.pop(j,None)
            if f is None:continue
            u=leftmul(f,win);cnt['row operations']+=1
            for k,v in L.items():
               g=minus(R0.get(k),leftmul(u,v))
               if g is None:R0.pop(k,None)
               else:R0[k]=g
            if not R0:rx.append(h)
         for h in rx:del M[h]
      residual=[]
      for i,R0 in M.items():
         residual.append([list(i),[[j,[[list(map(int,k)),str(w)]for k,w in L[0].to_dict().items()],list(L[1])]for j,L in R0.items()]])
      a=dict(legs=axes,pivots=len(record),full_column_rank=len(record)==len(T),record=record,residual=residual,counts=cnt,residual_r=len(M),residual_c=len({j for R0 in M.values()for j in R0}),seconds=time.perf_counter()-tm)
      out.append(a);print({k:v if k not in ('record','residual')else len(v)for k,v in a.items()},flush=True)
      (p/'F289-SPLIT-TEN-PARAMETER-LOCALIZED-DYAD-RANK.json').write_text(json.dumps(dict(source=J['source'],records=out,factors=[str(f)for f in factors],seconds=time.perf_counter()-tt,scope='Exact Q[x][D^-1] elimination; a full set of unit pivots proves all dyad columns remain independent at all field extensions and regular parameters. Only recombination on this chart, no general tensor rank claim.'),indent=2)+chr(10))
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 45)
