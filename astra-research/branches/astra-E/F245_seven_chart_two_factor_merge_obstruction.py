"""Exact localized tests for all direct two-factor merges in the full seven-parameter fixed-A chart."""
from itertools import combinations
from functools import lru_cache
from collections import defaultdict,Counter
from pathlib import Path
import json,time,sys
from flint import fmpq,fmpq_mpoly_ctx
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def run(path,mode):
   tt=time.perf_counter();J=json.loads(Path(path).read_text());R=J['records'][-1];F=R['surfaces'][0];dim=len(R['ids'])
   q,V=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source']);T=unpack(q,V)
   xnames=tuple(f'x{i+1}'for i in range(dim));ctx=fmpq_mpoly_ctx.get(xnames)
   D=ctx.from_dict({tuple(k):fmpq(w)for k,w in F['denominator']})
   factors=[f for f,k in D.factor()[1]]
   raw=[tuple((tuple(k),w)for k,w in L)for L in F['numerators']];lookup=list(dict.fromkeys([(),*raw]));ids={z:i for i,z in enumerate(lookup)};P=[ctx.from_dict({k:fmpq(w)for k,w in v})for v in lookup]
   I=[ids[z]for z in raw];assert not P[0]
   B=q[1]*q[2];C=q[2]*q[0];off=B+C
   VA=[]
   for U in T:
      A=U[0].entries();s=next(w for w in A if w);VA.append(tuple(w/s for w in A))
   X0=[[I[i*off:i*off+B]for i in range(len(VA))],[I[i*off+B:(i+1)*off]for i in range(len(VA))]]
   @lru_cache(None)
   def unit(a,b,c,d):
      M=P[a]*P[d]-P[c]*P[b]
      if not M:return None
      powers=[]
      for q in factors:
         u=0
         while not M.is_constant():
            f,r=divmod(M,q)
            if r:break
            M=f;u+=1
         powers.append(u)
      if not M.is_constant():return None
      return str(M),powers
   def unit_pair(A,B):
      pos=sorted({i for i,w in enumerate(A)if w}|{j for j,z in enumerate(B)if z})
      keys=sorted(combinations(pos,2),key=lambda p:(bool(A[p[0]] and B[p[1]])+bool(A[p[1]] and B[p[0]]),p))
      for i,j in keys:
         if (z:=unit(A[i],A[j],B[i],B[j]))is not None:return [i,j],z
      return None
   def normalized(a):
      if not a:return a
      for f in factors:
         while not a.is_constant():
            d,m=divmod(a,f)
            if m:break
            a=d
      return a / a.leading_coefficient()
   def inputs(A,B):
      D0={}
      pos=sorted({i for i,w in enumerate(A)if w}|{j for j,z in enumerate(B)if z})
      for i,j in combinations(pos,2):
         f=normalized(P[A[i]]*P[B[j]]-P[A[j]]*P[B[i]])
         if f:D0.setdefault(str(f),f)
      return list(D0.values())
   @lru_cache(None)
   def gb(S0):
      from sympy import symbols,groebner,Rational
      V0=symbols(' '.join(xnames)+ ' z')
      def py(f):
         T0=0
         for e,w in f.to_dict().items():
            x=Rational(str(w))
            for j,k in enumerate(e):
               if k:x*=V0[j]**int(k)
            T0+=x
         return T0
      S=[py(fmpq_mpoly_ctx.get(xnames).from_dict({tuple(k):fmpq(v)for k,v in W}))for W in S0]
      J=groebner(S+[py(D)*V0[-1]-1],*V0,domain='QQ',order='grevlex')
      K=[str(t.as_expr())for t in J.polys];return K==['1'],K
   def check(F):
      return gb(tuple(sorted(tuple(sorted((tuple(map(int,e)),str(w))for e,w in f.to_dict().items()))for f in F)))
   records=[];ct=Counter()
   for i,j in combinations(range(len(VA)),2):
      a,b=[unit_pair(X[i],X[j])for X in X0]
      if a is None:ct['B no fixed unit minor']+=1
      if b is None:ct['C no fixed unit minor']+=1
      if VA[i]==VA[j]:ok=a is not None and b is not None
      else:ok=a is not None or b is not None
      D0=dict(slots=[i,j],same_A=VA[i]==VA[j],B_unit_minor=a,C_unit_minor=b)
      if not ok:
         if mode:
            aa,bb=[inputs(X[i],X[j])for X in X0]
            tests=[X for w,X in zip((a,b),(aa,bb),strict=True)if w is None]if VA[i]==VA[j]else [aa+bb]
            R0=[check(X)for X in tests];ok=all(r for r,z in R0);D0['localized_ideal_checks']=R0
         ct['non-unit-minor merge tests']+=1
      D0['precludes_any_two_factor_merge']=ok
      if not ok:print('possibly exceptional slots',i,j,D0,flush=True);ct['unresolved']+=1
      records.append(D0)
   O=dict(source=J['source'],regular_domain='D != 0',all_slot_pairs=len(records),direct_two_factor_merge_excluded=sum(z['precludes_any_two_factor_merge']for z in records),counts=ct,records=records,seconds=time.perf_counter()-tt,
         scope='Pairwise direct two-factor merges in the displayed parameter chart, all nonzero D over algebraic closure using unit-minor/ideal tests; no multi-term rearrangement or global rank lower.')
   (p/'F245-SEVEN-PARAMETER-DIRECT-TWO-FACTOR-MERGE-CERTIFICATE.json').write_text(json.dumps(O,indent=2)+chr(10));print({k:v if k!='records'else len(v)for k,v in O.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 1)
