"""Exact localized no-collapse (or fixture discovery) within the seven-parameter fixed-A chart."""
from itertools import combinations
from collections import defaultdict,Counter
from pathlib import Path
import json,time,sys
from flint import fmpq,fmpq_mpoly_ctx
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def run(path,groebner):
   tt=time.perf_counter();J=json.loads(Path(path).read_text());R=J['records'][-1];F=R['surfaces'][0];dim=len(R['ids'])
   q,V=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source']);T=unpack(q,V)
   xnames=tuple(f'x{i+1}'for i in range(dim));ctx=fmpq_mpoly_ctx.get(xnames)
   D=ctx.from_dict({tuple(k):fmpq(w)for k,w in F['denominator']})
   factors=[f for f,k in D.factor()[1]]
   Fs=[ctx.from_dict({tuple(k):fmpq(w)for k,w in v})for v in F['numerators']]
   B=q[1]*q[2];C=q[2]*q[0];off=B+C
   def unit(a):
      if not a:return None
      pows=[]
      for q in factors:
         u=0
         while not a.is_constant():
            f,r=divmod(a,q)
            if r:break
            a=f;u+=1
         pows.append(u)
      if not a.is_constant():return None
      return str(a),pows
   def normalized(a):
      q=a
      if not q:return q
      for f in factors:
         while not q.is_constant():
            d,m=divmod(q,f)
            if m:break
            q=d
      return q / q.leading_coefficient()
   G=defaultdict(list)
   for i,V in enumerate(T):
      A=V[0].entries();s=next(w for w in A if w);G[tuple(w/s for w in A)].append(i)
   found=[];ct=Counter()
   for g,L in enumerate(G.values()):
      for axis,s in [(1,B),(2,C)]:
         U=[Fs[i*off+ (0 if axis==1 else B):i*off+(0 if axis==1 else B)+s] for i in L]
         if len(U)==1:R0=[((i,),w) for i,w in enumerate(U[0]) if w]
         else:R0=[((i,j),q)for i,j in combinations(range(s),2)if(q:=U[0][i]*U[1][j]-U[0][j]*U[1][i])]
         a=next(((key,z)for key,v in R0 if(z:=unit(v))is not None),None)
         D0=dict(group=g,term_ids=L,leg=axis,rank_needed=len(L),candidate_minors=len(R0),unit_minor=a)
         if a is not None:
            ct['unit minor']+=1
         else:
            Q={}
            for _,f in R0:
               U0=normalized(f);Q.setdefault(str(U0),U0)
            D0['nonunit_minor_classes']=len(Q);ct['needs ideal']+=1
            if groebner:
               from sympy import symbols,groebner as GB,Rational
               V0=symbols(' '.join(xnames)+ ' z')
               def py(f):
                  T0=0
                  for e,w in f.to_dict().items():
                     x=Rational(str(w))
                     for j,k in enumerate(e):
                       if k:x*=V0[j]**int(k)
                     T0+=x
                  return T0
               pol=[py(f)for f in Q.values()]+[V0[-1]*py(D)-1]
               J0=GB(pol,*V0,domain='QQ',order='grevlex')
               D0['localized_unit_ideal']=len(J0.polys)==1 and str(J0.polys[0].as_expr())=='1'
               D0['basis']=[str(t.as_expr())for t in J0.polys]
               if D0['localized_unit_ideal']:ct['localized unit ideal']+=1
               else:ct['unresolved']+=1
               print('ideal',g,axis,len(Q),D0['localized_unit_ideal'],time.perf_counter()-tt,flush=True)
         found.append(D0)
   O=dict(source=J['source'],facts=found,counts=ct,factorization=[str(f)for f in factors],seconds=time.perf_counter()-tt,
         scope='On the displayed seven-parameter chart at D≠0, each B/C factor group has the recorded unit-minor or ideal certificate. If both pair maps full, dyad rank cannot drop in this group; no claim about recoupling different A groups, alternate charts, or global matrix multiplication rank.')
   (p/'F244-SEVEN-PARAMETER-LOCALIZED-GROUP-RANK-CERTIFICATE.json').write_text(json.dumps(O,indent=2)+chr(10));print(ct,time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 1)
