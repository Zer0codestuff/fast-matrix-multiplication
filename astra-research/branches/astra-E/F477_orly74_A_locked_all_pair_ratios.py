"""Exact all-rational-ratio regular A/B and B/C pair exclusions, including affine continua."""
from flint import fmpq as Q,fmpq_poly as P,fmpq_mat as M
from F353_orly74_nonlinear_arc_all_rational_endpoints import det
from F258_stock_arithmetic_exact_beam import get
from F460_orly74_A_locked_extra_coincidences import conv
from F40_cross_group_rank_substitution import cols,rows,ys
from F389_orly74_five_chart_affine_deletion import affine
import json,gzip,itertools,time

def check(F,AV,menu,force):
 t=time.perf_counter();D=len(AV);n=len(F);m=len(F[0]);X=[M([[AV[j][i][k]for j in range(D)]+[v]for k,v in enumerate(F[i])])for i in range(n)]
 O=[]
 for i,j in menu:
  A,B=X[i],X[j];nodes=[A-z*B for z in range(D+2)];r=max(W.rank()for W in nodes);s=max(cols(W,range(D)).rank()for W in nodes)
  if not r:
   O.append(dict(pair=[i,j],identically_equal=True));continue
  ix=next(k for k,W in enumerate(nodes)if W.rank()==r);I=ys(nodes[ix]);J=ys(cols(nodes[ix],I).transpose())
  mu=det([[P([A[x,y],-B[x,y]])for y in I]for x in J]);assert mu(ix)
  poles=[]
  if r==s:
   for fid,L in force:
    if all(M(W.tolist()+[L]).rank()<=r for W in nodes):poles.append(fid)
   if not poles:
    O.append(dict(pair=[i,j],generic_regular_possible=True,generic_minor=list(map(str,mu.coeffs()))));continue
  rare=[]
  for z,e in mu.roots():
   if not z:continue
   U=A-z*B;V=cols(U,range(D));R=U.rank()
   if V.rank()<R:
    rare.append(dict(ratio=str(z),status='inconsistent'));continue
   L=[fid for fid,W in force if M(U.tolist()+[W]).rank()==R]
   rare.append(dict(ratio=str(z),status='pole'if L else 'could be regular',poles=L))
  O.append(dict(pair=[i,j],generic_inconsistent=(r!=s),generic_poles=poles,exceptional=rare,generic_minor=list(map(str,mu.coeffs()))))
 print('scope',D,len(menu),'unresolved',[(o['pair'],o.get('generic_regular_possible'),o.get('identically_equal'),[w for w in o.get('exceptional',[])if w['status']=='could be regular'])for o in O if o.get('generic_regular_possible')or o.get('identically_equal')or any(w['status']=='could be regular'for w in o.get('exceptional',[]))],time.perf_counter()-t,flush=True)
 return O
def run():
 J=json.load(gzip.open('F458-ORLY74-A-LOCKED-EXACT-14-DIMENSIONAL-WITNESS.json.gz','rt'));r=json.load(gzip.open('F466-ORLY74-A-LOCKED-EXACT-SYMBOLIC-B.json.gz','rt'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);menu=json.load(open('F476-ORLY74-B-PAIR-REGULAR-CHART-SCOUT.json'))['pair_menu']
 def allowed(I):
  Z=[]
  for fid,V in enumerate(r['conditional_den_factors']):
   if any(sum(w[:-1])>1 or any(w[j]for j in range(12)if j not in I)for w in V):continue
   L=[Q(0)]*(len(I)+1)
   for w in V:L[-1 if not sum(w[:-1])else I.index(next(j for j in I if w[j]))]=Q(w[-1])
   Z.append((fid,L))
  return Z
 AC=check(A,conv(J['A_directions']),menu,allowed(list(range(9))));BC=check(C,conv(J['C_directions']),menu,allowed(list(range(9,12))));F0=set(J['packet'])
 flip=check(A,conv(J['A_directions']),[(min(g,h),max(g,h))for g in F0 for h in range(n)if h not in F0 and g==min(F0)],allowed(list(range(9))))
 d=dict(source=J['source'],AB=AC,BC=BC,flip_A_compatibility=flip,scope='For a linear ratio pencil the ranks and implications hold generically by D+2 samples and degree bound D+1; a nonzero generic minor lists all exceptional rational ratios. Includes entire continuum of rational ratios, not higher-degree algebraic extensions.')
 open('F477-ORLY74-ALL-RATIONAL-PAIR-RATIOS-REGULAR.json','w').write(json.dumps(d,separators=(',',':'),default=int)+'\n')
if __name__=='__main__':run()
