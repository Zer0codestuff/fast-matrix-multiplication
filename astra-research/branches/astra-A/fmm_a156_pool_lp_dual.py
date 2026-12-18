"""Exact rational lower certificate from LP duals for finite integer product pools."""
from fmm_a153_exact_term_pool import *
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix

def matrix_build(S,sh,freeze):
    basis=sorted(set.union(*S));common=set.intersection(*S) if freeze else set()
    Q=[t for t in basis if t not in common];m,n,p=sh;E=defaultdict(int)
    for i,j,k in product(range(m),range(n),range(p)):E[((i*n+j)*n*p+j*p+k)*p*m+k*m+i]=1
    for t,_ in common:
        for i,b in sp(t,sh):E[i]-=b
    W=defaultdict(list)
    for i,(t,h) in enumerate(Q):
        for j,c in sp(t,sh):W[j].append((i,c))
    eq={};full=len(W)
    for i in set(W)|set(k for k,w in E.items() if w):
        v=tuple(W[i]);rhs=E[i]
        if v:eq.setdefault((v,rhs),i)
        else:assert not rhs
    R=[];C=[];V=[];d=[];keys=[]
    for i,((v,w),j) in enumerate(sorted(eq.items())):
        for p,q in v:R.append(i);C.append(p);V.append(q)
        d.append(w);keys.append(j)
    A=coo_matrix((np.asarray(V,dtype=np.int64),(R,C)),shape=(len(d),len(Q))).tocsr()
    return common,Q,A,np.asarray(d,dtype=np.int64),keys

def quote(A,b,ans,K=1000000):
    l=np.rint(ans.eqlin.marginals*K).astype(np.int64)
    g=A.transpose().dot(l);u=np.minimum(0,K-g)
    assert np.all(g+u<=K)
    num=int(b@l)+int(u.sum())
    return num,K,l,u

def save_result(sh,C,Z,choices,out):
    X=[w for w,_ in sorted(C)]+[w for p,(w,_) in zip(choices,Z) if int(round(p))]
    W=[(u,v,tuple(q*x for x in w)) for (u,v,w),q in X]
    from fmm_a03_targeted_flips import render
    render(sh,W,out);return len(W)

def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('output',type=Path);p.add_argument('inputs',nargs='+',type=Path)
  p.add_argument('--seconds',type=int,default=10);p.add_argument('--target',type=int,default=313)
  p.add_argument('--freeze',action='store_true');p.add_argument('--milp',action='store_true')
  a=p.parse_args()
  T=[srcdata(x) for x in a.inputs];sh=T[0][0];assert all(h==sh for h,w in T)
  S=[ pack(w) for h,w in T];F0=[]
  for group in (S,):
     C,Z,A,b,keys=matrix_build(group,sh,a.freeze);n=len(Z)
     ans=linprog(np.ones(n),A_eq=A,b_eq=b,bounds=(0,1),options={'time_limit':a.seconds})
     Q=dict(sources=[len(v) for v in group],fixed_intersection=len(C),mutable_products=n,
            matrix_shape=list(A.shape),matrix_nonzeros=A.nnz,lp_success=bool(ans.success),status=int(ans.status))
     if ans.success:
         num,K,l,u=quote(A,b,ans)
         Q.update(lp_lower_bound=float(ans.fun)+len(C),exact_rational_lower_bound_numerator=num+K*len(C),
                exact_rational_lower_bound_denominator=K,dual_nonzero_rows=int(np.count_nonzero(l)),
                dual_support=[[i,keys[i],int(w)] for i,w in enumerate(l) if w],upper_bound_dual_nonzero=int(np.count_nonzero(u)),
                certified_no_target=(num+K*len(C)>K*a.target))
         if np.all(np.abs(ans.x-np.rint(ans.x))<1e-8) and int(round(ans.fun))+len(C)<=a.target:
             x=np.rint(ans.x).astype(np.int64);assert np.array_equal(A@x,b)
             out0=a.output.with_name(a.output.stem+'-FULL-scheme.json');save_result(sh,C,Z,x,out0);Q['integral_scheme']=str(out0)
         if a.milp and not Q['certified_no_target'] and not Q.get('integral_scheme'):
             CC=LinearConstraint(A,b,b)
             U=milp(np.ones(n),integrality=np.ones(n),bounds=Bounds(0,1),constraints=CC,
                 options={'time_limit':a.seconds,'mip_rel_gap':0})
             Q['milp']=dict(status=int(U.status),message=U.message,lower_bound=getattr(U,'mip_dual_bound',None),
                           found=int(round(U.fun))+len(C) if U.fun is not None else None)
             if U.x is not None and U.fun is not None and round(U.fun)+len(C)<=a.target:
                 x=np.rint(U.x).astype(np.int64);assert np.array_equal(A@x,b)
                 out0=a.output.with_name(a.output.stem+'-FULL-scheme.json');save_result(sh,C,Z,x,out0);Q['integral_scheme']=str(out0)
     F0.append(Q)
     print({k:v if k!='dual_support' else len(v) for k,v in Q.items()},flush=True)
  with a.output.open('x') as q:json.dump(dict(source_files=[str(x) for x in a.inputs],format=sh,target=a.target,freeze=a.freeze,results=F0,
       scope='A rational dual lower bound applies to this finite product pool, not to arbitrary terms of an FMM decomposition.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
