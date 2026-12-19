"""Small exact field vs localised-integral paired-flag completeness comparison."""
from pathlib import Path
import json,sys,time
from sympy import Matrix
from audit_D38_multilevel_outer_flags import flags,read_atom,E,D0
from audit_D42_smith_flag_lattices import locscalar

def run(files):
 sources={x['source_id']:x for p in files for x in json.loads(Path(p).read_text())}
 D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 res=[];out=Path('audit_D42_smith_flag_catalog_result.json')
 for i,U in sources.items():
  R=U['source'];Q=R['shape'];T=read_atom(Q,D[R['file']]);axes=[]
  for j,d in enumerate(Q):
    if d>4:continue
    P=[tuple(m)for m,g in U['complete_flags'][j]];X=[dict(ring='Q',number=len(P))]
    before=P
    for ring,unit_primes in [('Z',()),('Z[1/2]',(2,)),('Z[1/3]',(3,))]:
       Z,stats=flags(T,j,tuple(range(1,d)),unit_primes=unit_primes)
       W=[tuple(m)for m,g in Z]
       def dom(U,V):return all(a|b==b for a,b in zip(U,V,strict=True))
       assert all(any(dom(z,p)for p in P)for z in W)
       if unit_primes:assert all(any(dom(z,w)for w in W)for z in before)
       else:before=W
       for m,G in Z:
          GG=Matrix(G);assert all(locscalar(v,unit_primes)for v in GG) and all(locscalar(v,unit_primes)for v in GG.inv())
       X.append(dict(ring=ring,number=len(W),lost_Q=[p for p in P if not any(dom(p,z)for z in W)],audit_stats=stats,flags=Z))
    axes.append(dict(axis=j,dim=d,comparisons=X));print(i,j,[x['number']for x in X],[len(x.get('lost_Q',[]))for x in X],flush=True)
  res.append(dict(source_id=i,source=R,axes=axes));out.write_text(json.dumps(res,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1:])
