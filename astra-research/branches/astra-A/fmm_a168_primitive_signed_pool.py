"""Signed primitive-product pool: rational l1 certificate and bounded integer support search."""
from fmm_a162_rational_rescaling_pool import *
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix,hstack,vstack,eye as speye,csr_matrix

def Adata(P,sh):
    m,n,p=sh;E=defaultdict(int)
    for i,j,k in product(range(m),range(n),range(p)):E[((i*n+j)*n*p+j*p+k)*p*m+k*m+i]=1
    W=defaultdict(list)
    for i,t in enumerate(P):
        for j,c in sp((t,1),sh):W[j].append((i,c))
    eq={}
    for i in set(W)|set(k for k,w in E.items() if w):
        v=tuple(W[i]);b=E[i]
        if v:eq.setdefault((v,b),i)
        else:assert not b
    c=[];r=[];q=[];d=[];keys=[]
    for i,((v,w),j) in enumerate(sorted(eq.items())):
        for p,a in v:r.append(i);c.append(p);q.append(a)
        d.append(w);keys.append(j)
    A=coo_matrix((np.asarray(q,dtype=np.int64),(r,c)),shape=(len(d),len(P))).tocsr()
    return A,np.asarray(d,dtype=np.int64),keys

def main():
  import argparse
  import numpy as np
  p=argparse.ArgumentParser()
  p.add_argument('output',type=Path);p.add_argument('native',nargs='+',type=Path)
  p.add_argument('--bridge',type=Path);p.add_argument('--slot',type=int,default=164);p.add_argument('--seconds',type=int,default=16)
  p.add_argument('--bound',type=int,default=3);p.add_argument('--milp',action='store_true');a=p.parse_args()
  T=[srcdata(f) for f in a.native];sh=T[0][0];assert all(h==sh for h,w in T)
  P=sorted(set(primitive_triple(t)[0] for h,w in T for t in w))
  if a.bridge:
     s,T=data(a.bridge);assert s==sh
     P.append(primitive_triple(T[a.slot])[0])
  A,b,keys=Adata(P,sh);n=len(P)
  L=hstack((A,-A),format='csr')
  sol=linprog(np.ones(2*n),A_eq=L,b_eq=b,bounds=(0,None),options={'time_limit':a.seconds})
  R=dict(format=sh,primitive_directions=n,has_bridge=bool(a.bridge),signed_lp_status=int(sol.status),shape=list(A.shape))
  if sol.success:
     u=np.rint(sol.eqlin.marginals*1000000).astype(np.int64)
     y=A.T@u
     q=max(1000000,int(np.max(np.abs(y))));assert np.all(np.abs(y)<=q)
     w=int(b@u);R.update(signed_l1_lp=float(sol.fun),exact_rational_l1_dual=[w,q],
       dual_sparse=[(int(e),int(v)) for e,v in zip(keys,u) if v])
     print({k:v if k!='dual_sparse' else len(v) for k,v in R.items()},flush=True)
     if a.milp and not (a.bound==1 and w>313*q):
         eye=speye(n,format='csr');D=vstack((hstack((A,csr_matrix(A.shape))),hstack((eye,-a.bound*eye)),hstack((-eye,-a.bound*eye))),format='csr')
         lower=np.concatenate([b,np.full(2*n,-np.inf)]);upper=np.concatenate([b,np.zeros(2*n)])
         C=LinearConstraint(D,lower,upper)
         low=np.concatenate([np.full(n,-a.bound),np.zeros(n)]);hi=np.concatenate([np.full(n,a.bound),np.ones(n)])
         z=milp(np.concatenate([np.zeros(n),np.ones(n)]),integrality=np.ones(2*n),bounds=Bounds(low,hi),
            constraints=C,options={'time_limit':a.seconds,'mip_rel_gap':0})
         R['bounded_support_milp']=dict(status=int(z.status),message=z.message,objective=z.fun,lower=getattr(z,'mip_dual_bound',None),bound=a.bound)
         if z.x is not None:
             p0=np.rint(z.x[:n]).astype(np.int64);assert np.array_equal(A@p0,b)
             r=int(np.count_nonzero(p0));R['bounded_support_milp']['verified_integer_incumbent_rank']=r
             if r<=313:
                 V=[(u,v,tuple(int(c)*x for x in w)) for (u,v,w),c in zip(P,p0) if c]
                 from fmm_a03_targeted_flips import render
                 f=a.output.with_name(a.output.stem+'-FULL-scheme.json');render(sh,V,f);R['exact_integer_decomposition']=str(f)
  with a.output.open('x') as q:json.dump(R,q,indent=2);q.write('\n')
  print({k:v if k!='dual_sparse' else len(v) for k,v in R.items()},flush=True)
if __name__=='__main__':main()
