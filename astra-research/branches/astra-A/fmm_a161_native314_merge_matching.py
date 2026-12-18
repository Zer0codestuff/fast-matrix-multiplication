"""Find an exact rank-313 assembly as old pool terms plus disjoint product merges."""
from fmm_a159_native_integral_pool_closure import *
from scipy.sparse import hstack,vstack,csr_matrix
def merge_pairs(Z,sh):
    H=[defaultdict(list) for _ in range(3)]
    for i,((V,s),j) in enumerate(Z):
       for k in range(3):
          a,b=(k+1)%3,(k+2)%3;H[k][(V[a],V[b])].append(i)
    R=[]
    for k in range(3):
       for w in H[k].values():
          for i,j in combinations(w,2):
              V,s=Z[i][0];W,t=Z[j][0];u=list(V);u[k]=add(V[k],W[k],a=s,b=t)
              if not any(u[k]):z=None
              else:
                 z=new_term(u)
                 if z is None:continue
              R.append((i,j,z))
    return R
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('output',type=Path);p.add_argument('inputs',nargs='+',type=Path)
  p.add_argument('--seconds',type=int,default=30);p.add_argument('--old-ceiling',type=int,default=318)
  a=p.parse_args()
  T=[srcdata(x) for x in a.inputs];sh=T[0][0];assert all(h==sh for h,w in T)
  S=[ pack(w) for h,w in T];C,Z,A,b,keys=matrix_build(S,sh,False);assert not C
  n=len(Z);E=merge_pairs(Z,sh);m=len(E);d=A.shape[0]
  P0=hstack([A,csr_matrix((d,m))],format='csr')
  I=np.arange(n,dtype=np.int64)
  rows=I.tolist();cols=I.tolist();coef=[-1]*n
  for z,(i,j,w) in enumerate(E):
     rows += [i,j];cols += [n+z,n+z];coef += [1,1]
  L=coo_matrix((np.asarray(coef,dtype=np.int64),(rows,cols)),shape=(n,n+m)).tocsr()
  W=np.concatenate([np.ones(n),np.asarray([-2 if w is None else -1 for i,j,w in E],dtype=np.int64)])
  Old=np.concatenate([np.ones(n),np.zeros(m)])
  C0=vstack([P0,L,csr_matrix(W[None]),csr_matrix(Old[None])],format='csr')
  lb=np.concatenate([b,np.full(n+2,-np.inf)]);ub=np.concatenate([b,np.zeros(n),[313,a.old_ceiling]])
  con=LinearConstraint(C0,lb,ub);bs=Bounds(0,1)
  sol=milp(W,integrality=np.ones(n+m),bounds=bs,constraints=con,options={'time_limit':a.seconds,'mip_rel_gap':0})
  R=dict(format=sh,old_pool_size=n,merge_edges=m,status=int(sol.status),message=sol.message,
         old_selected_term_ceiling=a.old_ceiling,dual_bound=getattr(sol,'mip_dual_bound',None))
  if sol.x is not None:
     x=np.rint(sol.x).astype(np.int64)
     v=C0@x;assert np.all(v<=ub) and np.all(v>=lb)
     assert np.all(x>=0) and np.all(x<=1)
     removed=set();B=[]
     for j in np.flatnonzero(x[n:]):
         i,k,w=E[j]
         assert i not in removed and k not in removed and x[i] and x[k];removed|={i,k}
         if w:B.append(w)
     B.extend(z[0] for i,z in enumerate(Z) if x[i] and i not in removed)
     assert len(B)==round(float(sol.fun))<=313
     f=a.output.with_name(a.output.stem+'-FULL-scheme.json')
     from fmm_a03_targeted_flips import render
     V=[(u,v,tuple(q*x for x in w)) for (u,v,w),q in B];render(sh,V,f)
     R.update(rank=len(B),explicit_scheme=str(f))
  with a.output.open('x') as q:json.dump(R,q,indent=2);q.write('\n')
  print(R,flush=True)
if __name__=='__main__':main()
