"""No-zero certificate for the eight F466 pending B rows, exact or scoped modular."""
from flint import fmpq as Q,fmpq_mpoly_ctx,fmpq_mat as M
import gzip,json,sys,time,itertools
from sympy.polys.rings import ring
from sympy.polys.domains import QQ,GF
from sympy.polys.groebnertools import groebner
from sympy.polys.orderings import grevlex
from F40_cross_group_rank_substitution import cols as QC,rows as QR,ys

def run(mod,case):
 t=time.perf_counter();J=json.load(gzip.open('F466-ORLY74-A-LOCKED-EXACT-SYMBOLIC-B.json.gz','rt'));r=J['rows'][case]
 gvars=[2,3,4,5,6,7,8,10];gvars=[i for i in gvars if any(v[i]for v in r['denominator'])or any(v[i]for u in r['numerators']for v in u)]
 D=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in gvars));P=lambda T:D.from_dict({tuple(m[i]for i in gvars):Q(m[-1])for m in T});d=P(r['denominator']);Fs=[f for f,e in d.factor()[1]];R0=[P(v)for v in r['numerators']if v]
 def canonical(P):
  if not P:return P
  for f in Fs:
   while P.total_degree()>=f.total_degree()and not P%f:P=P//f
  v=P.leading_coefficient();return P/v
 R0=[canonical(v)for v in R0];P0=None
 while P0!=len(R0):
  P0=len(R0); J0=[v.to_dict()for v in R0];mono=sorted(set(e for t in J0 for e in t),key=lambda e:(sum(e),tuple(-i for i in e[::-1])),reverse=True)
  W=M([[V.get(e,0)for e in mono]for V in J0]);G,rk=W.rref();R0=[canonical(D.from_dict({e:v for e,v in zip(mono,w,strict=True)if v}))for w in G.tolist()[:rk]]
 R0.sort(key=lambda f:(f.total_degree(),len(f.to_dict())))
 print('slot',case,'prime',mod,'vars',gvars,'stripped',[(r.total_degree(),len(r.to_dict()))for r in R0], 'den',d.factor(),time.perf_counter()-t,flush=True)
 if any(R.total_degree()==0 for R in R0):
  print('unit after exact linear stripping',flush=True);return
 dom=GF(mod)if mod else QQ
 V,*x=ring(','.join([*(f'x{i}'for i in gvars),'z']),dom,order=grevlex)
 def rconv(p):
  g={}
  for k,v in p.to_dict().items():
   u=dom(int(v.numerator))
   c=dom(int(v.denominator))
   if not c:raise ValueError('bad prime')
   g[(*k,0)]=dom.quo(u,c)
  return V.from_dict(g)
 G=[rconv(p)for p in R0];G.append(x[-1]*rconv(d)-V.one)
 rs=groebner(G,V,method='f5b')
 out=dict(slot=case,characteristic=mod,variables=gvars,unit=rs==[V.one],basis=[str(p)for p in rs],minutes=(time.perf_counter()-t)/60,scope='Saturation by this row denominator; Q run is a regular-chart proof if exact. Modular run alone is only a diagnostic.')
 print('complete',case,mod,out['unit'],[(max(map(sum,p.monoms()),default=-1),len(p))for p in rs],time.perf_counter()-t,flush=True)
 open(f'F472-ORLY74-B-ZERO-SATURATION-slot{case}-p{mod}.json','w').write(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
