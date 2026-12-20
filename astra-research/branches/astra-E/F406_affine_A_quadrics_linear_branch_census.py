"""Exact irreducible-factor branching of the fixed-C affine-jet quadrics."""
from collections import Counter
from itertools import product,combinations_with_replacement
from flint import fmpq,fmpq_mat,fmpq_mpoly_ctx
from sympy import symbols,Poly,sympify
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def run(path,cap):
  t0=time.perf_counter();J=json.loads((p/path).read_text());d=len(J['known_tangent_slots'])
  X=symbols(f'x:{d}');H=[Poly(sympify(v.replace('^','**'),locals={str(x):x for x in X}),*X,domain='QQ')for v in J['equations']]
  Q=[]
  for h in H:
      M=fmpq_mat(d,d)
      for u,v in h.terms():
        assert sum(u)==2
        i,j=[i for i,w in enumerate(u)for _ in range(w)]
        v=fmpq(str(v))
        if i==j:M[i,i]=v
        else:M[i,j]=M[j,i]=v/2
      Q.append(M)
  def canon(U):
     R,r=U.transpose().rref();assert r==U.ncols()
     return rows(R,list(range(r))).transpose()
  def represent(M):
     return tuple(tuple(r)for r in M.transpose().tolist())
  V=fmpq_mat([[int(i==j)for j in range(d)]for i in range(d)])
  def as_poly(X,r):
     C=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in range(r)))
     return [C.from_dict({tuple(int(i==k)+int(j==k)for k in range(r)):w for (i,j),w in zip(combinations_with_replacement(range(r),2),V,strict=True)if w})for V in X]
  todo=[V];seen={represent(V)};ends=[];stats=Counter();truncated=False
  while todo:
     U=todo.pop();r=U.ncols()
     if not r:stats['zero only']+=1;continue
     Y=[]
     for A in Q:
         V=U.transpose()*A*U
         Y.append([V[i,j]*(2 if i!=j else 1)for i,j in combinations_with_replacement(range(r),2)])
     M=fmpq_mat(Y);I=ys(M.transpose());D=rows(M,I)
     split=None
     for V in as_poly(D.tolist(),r):
        _,fac=V.factor()
        if all(g.total_degree()==1 for g,e in fac):
           split=fac
           if len(split)==1:break
     if split:
        for B,m in split:
          T=[fmpq(0)]*r
          for i,w in B.to_dict().items():
            assert sum(i)==1
            T[next(j for j,k in enumerate(i)if k)]=w
          K=canon(U*null(fmpq_mat([T])))
          key=represent(K)
          if key not in seen:seen.add(key);todo.append(K)
        stats['linear factor branch']+=1
     else:
        status='quadratic-zero linear carrier'if D.nrows()==0 else 'remaining nonsplit quadrics'
        ends.append(dict(dimension=r,status=status,equation_rank=D.nrows(),ambient_tangent_basis=[[str(w)for w in V]for V in U.transpose().tolist()],
          remaining_equations=list(map(str,as_poly(D.tolist(),r)))))
        stats[status]+=1
     if len(seen)>=cap:truncated=True;break
  maxr=max(x['dimension']for x in ends if x['status']=='quadratic-zero linear carrier')
  O=dict(source=path,classes=stats,examined=len(seen),frontier=len(todo),truncated=truncated,maximum_free_dimension_seen=maxr,
     carriers=sorted(ends,key=lambda e:(e['dimension'],-e['equation_rank']),reverse=True),seconds=time.perf_counter()-t0,
     scope='Exact factor implications; unsplit carriers are not solved. Max dimension refers only to zero-quadratic linear leaves, not arbitrary affine pencils.')
  (p/f'F406-ORLY74-AFFINE-A-QUADRATIC-CARRIERS-cap{cap}.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
  print({k:v if k!='carriers'else len(v)for k,v in O.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
