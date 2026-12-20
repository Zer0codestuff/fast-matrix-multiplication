"""After A-packet GL2, possible B-and-C coincidence with an outside term."""
from flint import fmpq as Q,fmpq_mpoly_ctx
from F258_stock_arithmetic_exact_beam import get
from F460_orly74_A_locked_extra_coincidences import conv
from F473_orly74_A_locked_quotient_dyad_poles import det
from itertools import combinations
import gzip,json,time

def run():
 t=time.perf_counter();J=json.load(gzip.open('F458-ORLY74-A-LOCKED-EXACT-14-DIMENSIONAL-WITNESS.json.gz','rt'));r=json.load(gzip.open('F466-ORLY74-A-LOCKED-EXACT-SYMBOLIC-B.json.gz','rt'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);D=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in range(12)));X=D.gens();Z=D.constant(0)
 imp=lambda R:D.from_dict({tuple(k[:-1]):Q(k[-1])for k in R});F=list(map(imp,r['conditional_den_factors']));CV=conv(J['C_directions']);g,h=J['packet']
 def unit(U):
  if not U:return False
  for f in F:
   while U.total_degree()>=f.total_degree()and not U%f:U=U//f
  return not U.total_degree()
 sup=[{k for k,R in enumerate(U['numerators'])if R}for U in r['rows']];hard=[{k for k in X if unit(imp(U['numerators'][k]))}for X,U in zip(sup,r['rows'],strict=True)]
 C1=[[D.constant(u)+sum((V[i][j]*X[9+v]for v,V in enumerate(CV)if V[i][j]),Z)for j,u in enumerate(U)]for i,U in enumerate(C)]
 ans=[]
 for i in range(n):
  if i in (g,h):continue
  if hard[i]-(sup[g]|sup[h]):
   ans.append(dict(slot=i,excluded='B unit outside packet support',coordinate=min(hard[i]-(sup[g]|sup[h]))));continue
  minors=[]
  for I in combinations(range(len(C1[i])),3):
   V=det([[C1[j][k]for k in I]for j in [g,h,i]],D)
   if not V:continue
   if unit(V):
    ans.append(dict(slot=i,excluded='C unit minor',coordinates=I));break
   minors.append(V)
  else:
   if not minors:ans.append(dict(slot=i,possible=True,status='C always in packet plane'));continue
   # Two mixed 3x3 rows: because B packet supports disjoint, select a unit
   # coordinate from each and look for a B_i-only independent support.
   B1=[list(map(imp,r['rows'][j]['numerators']))for j in (g,h,i)]
   for I in combinations(range(len(B1[0])),3):
    V=det([[U[k]for k in I]for U in B1],D)
    if unit(V):
     ans.append(dict(slot=i,excluded='B unit minor',coordinates=I));break
   else:ans.append(dict(slot=i,possible=True,status='needs multiple minor or coupled check',C_witnesses=len(minors)))
 print('possible',[s for s in ans if s.get('possible')],time.perf_counter()-t,flush=True)
 O=dict(source=J['source'],packet=J['packet'],records=ans,scope='For either changed packet term to share B and C with an outsider, both outsider factors must be in corresponding two-term planes. Unit-coordinate/minor guards are over entire regular 12-dimensional control chart; an unexcluded packet is not a coincidence.')
 open('F478-ORLY74-POSTFLIP-B-C-PAIR-SCREEN.json','w').write(json.dumps(O,separators=(',',':'),default=int)+'\n')
if __name__=='__main__':run()
