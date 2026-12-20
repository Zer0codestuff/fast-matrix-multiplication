"""All affine x2,x3 pole strata for the full stacked quotient [M;E] dyad rank."""
from flint import fmpq as Q,fmpq_poly,fmpq_mat as M,fmpq_mpoly_ctx
import gzip,json,itertools,time
from F389_orly74_five_chart_affine_deletion import affine

def run():
 t=time.perf_counter();J=json.load(gzip.open('F473-ORLY74-QUOTIENT-DYAD-PIVOT-POLES.json.gz','rt'));V=json.load(gzip.open('F466-ORLY74-A-LOCKED-EXACT-SYMBOLIC-B.json.gz','rt'))
 N=[z['factor']for x in J['pivot_blocks']for z in x['factors']if z['regular_exception']];seen={tuple(tuple(w)for w in R):R for R in N};N=list(seen.values());OLD=V['conditional_den_factors'];n=J['dim_quotient'];src=J['quotient_matrix']+J['residual_matrix']
 def lin(G):
  W=[Q(0)]*3
  for v in G:
   assert sum(v[:-1])<=1 and not any(v[k]for k in range(12)if k not in [2,3])
   W[0 if sum(v[:-1])==0 else 1 if v[2]else 2]=Q(v[-1])
  return W
 L=[lin(G)for G in N]
 def sub(J0):
  if not J0:return [Q(0),Q(0)],M([[1,0],[0,1]])
  a=M([L[j][1:]for j in J0]);b=M(len(J0),1,[-L[j][0]for j in J0]);x,K=affine(a,b)
  return (x.entries(),K)if x is not None else (None,None)
 cases={}
 for r in range(3):
  for ids in itertools.combinations(range(len(N)),r):
   x,K=sub(ids)
   if x is None:continue
   key=tuple(i for i,w in enumerate(L)if w[0]+sum(u*v for u,v in zip(x,w[1:],strict=True))==0 and not any((M(1,2,w[1:])*K).entries()))
   cases.setdefault(key,(x,K))
 out=[]
 for ids,(x,K) in sorted(cases.items(),key=lambda q:(len(q[0]),q[0])):
  if not ids:continue
  C=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in range(12)));G0=C.gens();G=list(G0);Z=C.constant(0);one=C.constant(1)
  for j in range(2):G[2+j]=C.constant(x[j])+sum((K[j,l]*G[2+l]for l in range(K.ncols())),Z) if j==0 else C.constant(x[j])+sum((K[j,l]*G0[2+l]for l in range(K.ncols())),Z)
  # Recompute uniformly without accidental alias if the first row is changed.
  for j in range(2):G[2+j]=C.constant(x[j])+sum((K[j,l]*G0[2+l]for l in range(K.ncols())),Z)
  def imp(T):
   z=Z
   for m in T:
    b=C.constant(Q(m[-1]))
    for j,d in enumerate(m[:-1]):
     if d:b*=G[j]**d
    z+=b
   return z
  den=[imp(q)for q in OLD]+[imp(q)for j,q in enumerate(N)if j not in ids]
  if any(not q for q in den):
   out.append(dict(ids=ids,status='empty on regular chart'));continue
  fac=list({tuple(sorted(p.to_dict().items())):p for q in den for p,e in q.factor()[1]}.values())
  def unit(v):
   if not v:return False
   for u in fac:
    while v.total_degree()>=u.total_degree()and not v%u:v=v//u
   return int(v.total_degree())==0
  W=[[imp(U)for U in R]for R in src];active=list(range(n));rows=list(range(len(W)));pivs=[]
  for k in range(n):
   can=sorted((int(W[i][j].total_degree()),len(W[i][j].to_dict()),i,j)for j in active for i in rows if W[i][j]);cur=next(((i,j)for d,w,i,j in can if unit(W[i][j])),None)
   if cur is None:break
   i,j=cur;piv=W[i][j];rows.remove(i);active.remove(j)
   for a in rows:
    a0=W[a][j]
    if not a0:continue
    g=piv.gcd(a0);c=piv//g;d=a0//g
    for b in active:W[a][b]=c*W[a][b]-d*W[i][b]
    W[a][j]=Z
   pivs.append([i,j,[[*map(int,e),str(w)]for e,w in sorted(piv.to_dict().items())]])
  rec=dict(ids=ids,remaining_variables=int(K.ncols()),rank=len(pivs),pivots=pivs,remaining_columns=active,residual_nnz=sum(bool(W[i][j])for i,j in itertools.product(rows,active)))
  print({k:v for k,v in rec.items()if k!='pivots'},time.perf_counter()-t,flush=True)
  out.append(rec)
 f=dict(source=J['source'],new_pole_factors=N,cases=out,scope='Exhausts all nonempty affine strata in (x2,x3), allowing no original B-solver poles. Every recorded pivot divides a product of certified nonzero factors, so the stack calculation is valid at every parameter in its stratum. A rank shortfall is not by itself a rank loss.')
 open('F474-ORLY74-QUOTIENT-ALL-REGULAR-POLE-STRATA.json','w').write(json.dumps(f,separators=(',',':'),default=int)+'\n')
if __name__=='__main__':run()
