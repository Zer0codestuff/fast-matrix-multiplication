"""Actual invariant operator determinants, distinct from B solver denominators."""
from F473_orly74_A_locked_quotient_dyad_poles import det
from flint import fmpq as Q,fmpq_mpoly_ctx
import gzip,json,time

def run():
 t=time.perf_counter();J=json.load(open('F465-ORLY74-A-LOCKED-COMPRESSED-ATOM-LEDGER.json'));B=json.load(gzip.open('F466-ORLY74-A-LOCKED-EXACT-SYMBOLIC-B.json.gz','rt'));r=J['invariant_rank'];D=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in range(J['input_vars'])));vs=D.gens();A=[[D.constant(int(i==j))for j in range(r)]for i in range(r)]
 for H,L in J['atoms']:
  p=D.constant(1)
  for i in H:p*=vs[i]
  for i,j,w in L:A[i][j]+=Q(w)*p
 read=lambda R:D.from_dict({tuple(k[:-1]):Q(k[-1])for k in R})
 norm=lambda w:w/w.leading_coefficient()
 old=list(map(lambda P:norm(read(P)),B['conditional_den_factors']));O=[]
 for I in J['SCC']:
  d=det([[A[i][j]for j in I]for i in I],D);assert d
  fs=[dict(factor=[[*(int(i)for i in e),str(v)]for e,v in sorted(f.to_dict().items())],regular_exception=norm(f)not in old,exp=e)for f,e in d.factor()[1]]
  rec=dict(block=I,det_terms=len(d.to_dict()),factors=fs);O.append(rec);print(I,len(d.to_dict()),[(len(r['factor']),r['regular_exception'],r['exp'])for r in fs],time.perf_counter()-t,flush=True)
 for Z in O:
  for w in Z['factors']:
   if w['regular_exception']:print('NEW',Z['block'],read(w['factor']),flush=True)
 out=dict(source=J['source'],invariant_rank=r,blocks=O,scope='Actual restriction of the full AC dyad operator to the 53-dimensional invariant subspace. Any zero of a determinant factor compatible with the B solve denominators immediately reduces AC dyad rank at a still-exact tensor.')
 open('F475-ORLY74-A-LOCKED-INVARIANT-DETERMINANT.json','w').write(json.dumps(out,separators=(',',':'),default=int)+'\n')
if __name__=='__main__':run()
