"""Symbolic exact B factors via small SCCs, and regular-chart nonzero certificates."""
from flint import fmpq as Q,fmpq_mat as MM,fmpq_mpoly_ctx
from F411_sparse_poly_primitive_row_solve import bareiss
from F40_cross_group_rank_substitution import cols
from itertools import product
import gzip,hashlib,json,time

def run():
 t0=time.perf_counter();J=json.load(open('F465-ORLY74-A-LOCKED-COMPRESSED-ATOM-LEDGER.json'));n=J['invariant_rank'];d=J['input_vars'];D=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in range(d)));Z=D.constant(0);one=D.constant(1);vs=D.gens();M=[[D.constant(int(i==j))for j in range(n)]for i in range(n)];Y=[[D.constant(Q(w))for w in v]for v in J['baseline_B']];m=len(Y[0]);Bs=J['SCC'];Rf=[[Q(w)for w in v]for v in J['inv_basis']]
 for I,V in J['atoms']:
  u=one
  for i in I:u*=vs[i]
  for i,j,w in V:M[i][j]+=Q(w)*u
 def lcm(x,y):return x*(y//x.gcd(y)) if x!=y and y!=one else x
 def reduce(V,d0):
  g=d0
  for v in V:
   if v:g=g.gcd(v)
   if g.total_degree()==0:break
  if g!=one:V=[v//g for v in V];d0=d0//g
  return V,d0
 def dump(w):return [[*map(int,e),str(v)]for e,v in sorted(w.to_dict().items())]
 X={};det=[];bases=[]
 while Bs:
  J0=next(B for B in Bs if all(not M[i][j]or j in B or j in X for i in B for j in range(n)));Bs.remove(J0);L=[j for j in X if any(M[i][j]for i in J0)];d0=one
  for j in L:d0=lcm(d0,X[j][1]);
  Y0=[[v*d0-sum((M[i][j]*X[j][0][u]*(d0//X[j][1])for j in L if M[i][j]and X[j][0][u]),Z)for u,v in enumerate(Y[i])]for i in J0]
  V,d1=bareiss([[M[i][j]for j in J0]for i in J0],Y0,D);det.append(d1)
  for i,W in zip(J0,V,strict=True):X[i]=reduce(W,d1*d0)
  for i in J0:
   d2=one;L1=[j for j in X if M[i][j]]
   for j in L1:d2=lcm(d2,X[j][1]);
   assert all(Y[i][k]*d2==sum((M[i][j]*X[j][0][k]*(d2//X[j][1])for j in L1 if X[j][0][k]),Z)for k in range(m))
  bases.append(dict(block=J0,solve_den_degree=d1.total_degree(),solve_den_terms=len(d1.to_dict()),max_B_row_terms=max(sum(len(w.to_dict())for w in X[i][0])for i in J0)))
  print('block',bases[-1],len(X),time.perf_counter()-t0,flush=True)
 factors=list({tuple(sorted(f.to_dict().items())):f for w in det for f,e in w.factor()[1]}.values());N=[];out=[];sha=hashlib.sha256()
 def regular(w):
  if not w:return False
  for f in factors:
   while w.total_degree()>=f.total_degree() and not w%f:w=w//f
  return w.total_degree()==0
 for i,V in enumerate(Rf):
  d0=one;L=[j for j,w in enumerate(V)if w];assert L
  for j in L:d0=lcm(d0,X[j][1]);
  B=[sum((V[j]*X[j][0][k]*(d0//X[j][1])for j in L if X[j][0][k]),Z)for k in range(m)];B,d0=reduce(B,d0);rec=dict(slot=i,denominator=dump(d0),numerators=[dump(w)for w in B]);s=json.dumps(rec,separators=(',',':'));sha.update(s.encode());N.append(rec)
  choices=[j for j,w in enumerate(B)if regular(w)]
  if choices:out.append(dict(slot=i,no_zero_regular=True,one_coordinate=choices[0]));continue
  terms=[U.to_dict()for U in B];mono=sorted(set(e for U in terms for e in U));C=MM([[G.get(e,0)for e in mono]for G in terms]);rk=C.rank();known=[]
  for G in [one,*factors]:
   if not set(G.to_dict()).issubset(mono):continue
   R=MM(C.tolist()+[[G.to_dict().get(e,0)for e in mono]])
   if R.rank()==rk:known.append(dump(G));break
  out.append(dict(slot=i,no_zero_regular=bool(known),linear_combination=known or None,terms=len(mono),coefficient_rank=rk,used_variables=[i for i in range(d)if any(e[i]for e in mono)]))
 print('symbolic complete; no-zero',sum(r['no_zero_regular']for r in out),'pending',[r for r in out if not r['no_zero_regular']],time.perf_counter()-t0,flush=True)
 O=dict(source=J['source'],conditional_den_factors=[dump(w)for w in factors],rows=N,exact_B_rows=74,coefficient_digest=sha.hexdigest(),SCC=J['SCC'],block_stats=bases,certificates=out,scope='Every exact B on the fixed 9A/3C chart is solved symbolically via 53-dimensional invariant coordinate blocks. Nonzero certificates apply wherever listed solve denominator factors are nonzero. Optional same-A flip after solve is separate.')
 with gzip.open('F466-ORLY74-A-LOCKED-EXACT-SYMBOLIC-B.json.gz','wt')as f:json.dump(O,f,separators=(',',':'),default=int)
if __name__=='__main__':run()
