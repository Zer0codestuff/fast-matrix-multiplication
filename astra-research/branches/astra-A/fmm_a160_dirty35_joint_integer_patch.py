"""Simultaneous bounded integer patches through a sparse multiple-choice exact-residual MILP."""
from fmm_a149_dirty35_joint_lattice_search import *
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix,hstack,vstack,eye as speye
def term_tensor(t):
    return np.einsum('i,j,k->ijk',*t)
def variants(t,E,t0,limit,bound,rng):
    W=[];A=E
    def score(V):
       z=(term_tensor(V)-t0).reshape(-1);e=A.reshape(-1)
       q=int(2*e@z-z@z)
       return q,np.count_nonzero(z)
    # All one-coordinate perturbations, then paired perturbations on
    # their most relevant atoms.  Each keeps the chosen binary support.
    J=[]
    for k in range(3):
       for i,x in enumerate(t[k]):
          for a in (-2,2):
              if abs(int(x)+a)>bound:continue
              P=[u.copy() for u in t];P[k][i]+=a
              q,n=score(P);J.append((q,n,k,i,a,P))
    J.sort(key=lambda x:(-x[0],x[1],x[2],x[3],x[4]))
    for q,n,k,i,a,P in J[:limit]:W.append((q,n,P))
    P0=J[:min(limit,19)]
    for x,y in combinations(P0,2):
       _,_,k,i,a,_=x;_,_,l,j,b,_=y
       if k==l and i==j:continue
       v=[w.copy() for w in t];v[k][i]+=a;v[l][j]+=b
       q,n=score(v);W.append((q,n,v))
    W.sort(key=lambda z:(-z[0],z[1]))
    V=[];seen=set()
    for q,n,v in W:
       key=tuple(tuple(w.tolist()) for w in v)
       if key in seen:continue
       seen.add(key);V.append(v)
       if len(V)>=limit*2:break
    return V
def round0(A,B,limit,bound,rng,seconds):
    E=res(B,A);assert not np.any(E%2);target=(E//2).reshape(-1);d=len(target);N=len(B)
    P0=[];Q=[];g=[];nnz=0;rows=[];cols=[];coeff=[]
    for r,t in enumerate(B):
       t0=term_tensor(t)
       for w in variants(t,E,t0,limit,bound,rng):
           p=(term_tensor(w)-t0).reshape(-1)//2
           assert np.all((term_tensor(w)-t0).reshape(-1)%2==0)
           q=np.flatnonzero(p)
           if not len(q):continue
           j=len(P0);P0.append(w);g.append(r)
           rows.extend(q.tolist());cols.extend([j]*len(q));coeff.extend(p[q].tolist())
    n=len(P0)
    X=coo_matrix((np.asarray(coeff,dtype=np.int64),(rows,cols)),shape=(d,n)).tocsr()
    # Restrict to actual equations with potential correction or nonzero RHS.
    I=np.flatnonzero(np.asarray(X.getnnz(axis=1)).reshape(-1)+np.abs(target))
    Y=X[I];U=target[I]
    Q=coo_matrix((np.ones(n,dtype=np.int64),(g,np.arange(n))),shape=(N,n)).tocsr()
    ell=len(I);S=speye(ell,format='csr',dtype=np.int64)
    R=hstack((Y,S,-S),format='csr')
    from scipy.sparse import csr_matrix
    Q=hstack((Q,csr_matrix((N,2*ell))),format='csr')
    Z=vstack((R,Q),format='csr');cost=np.concatenate([np.zeros(n),np.ones(2*ell)])
    lo=np.concatenate([U,np.zeros(N)]);hi=np.concatenate([U,np.ones(N)])
    lb=np.zeros(n+2*ell);ub=np.concatenate([np.ones(n),np.full(2*ell,np.inf)])
    constraints=LinearConstraint(Z,lo,hi);integrality=np.concatenate([np.ones(n),np.zeros(2*ell)])
    r=milp(cost,integrality=integrality,bounds=Bounds(lb,ub),constraints=constraints,
        options={'time_limit':seconds,'mip_rel_gap':0})
    m=dict(status=int(r.status),message=r.message,variables=n,active_equations=ell,
           initial_l1_half=int(np.abs(U).sum()),lp_or_mip_lower=getattr(r,'mip_dual_bound',None),primal_slack=r.fun,
           examined_integer_incumbent=r.x is not None)
    if r.x is None:return B,m
    y=np.rint(r.x[:n]).astype(np.int64)
    assert np.all(y>=0) and np.all(y<=1)
    for k in range(N):assert sum(y[j] for j,u in enumerate(g) if u==k)<=1
    V=clone(B)
    for i in np.flatnonzero(y):V[g[i]]=P0[i]
    E1=res(V,A)
    assert np.array_equal(U-Y@y,(E1//2).reshape(-1)[I])
    m['verified_residual']=loss(E1);m['modified_slots']=int(y.sum())
    return V,m
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('blocks',type=Path);p.add_argument('seed',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--seconds',type=int,default=10);p.add_argument('--rounds',type=int,default=4)
  p.add_argument('--limit',type=int,default=24);p.add_argument('--bound',type=int,default=20)
  p.add_argument('--seed-value',type=int,default=4477731)
  a=p.parse_args()
  sh,T=data(a.input);D=json.loads(a.seed.read_bytes());ids=D['ids']
  Y,W,A=setup(T,ids);rng=Random(a.seed_value)
  B=[[np.asarray(z,dtype=np.int64) for z in v] for v in D['compact_integer_witness']]
  E=res(B,A);best=clone(B);before=loss(E);mn=before;L=[]
  assert np.all(E%2==0) and list(before)==D['best_exact_residual']
  print('initial compact',A.shape,mn,flush=True)
  for z in range(a.rounds):
      V,r=round0(A,B,a.limit,a.bound,rng,a.seconds)
      a0=loss(res(V,A));print(z,r,flush=True);L.append(r)
      if a0<mn:mn=a0;best=clone(V)
      if not mn[0]:break
      if a0<loss(res(B,A)):
          B=V
      else:
          B=clone(best);E=res(B,A);kick(B,E,rng,2,a.bound,rng.choice([1,2,4,8]));axes=[0,1,2]
          for k in axes:whole_mode(B,A,k,a.bound,rng,tries=3)
  E=res(best,A);assert loss(E)==mn
  R=dict(format=sh,ids=ids,old_count=len(ids),lll_compact_shape=list(A.shape),
      initial_residual=before,best_exact_residual=mn,iterations=L,
      compact_integer_witness=[[list(map(int,w)) for w in v] for v in best],
      best_mod2_exact=True,scope='Finite simultaneous-neighborhood integer patch search. Nonzero residual does not prove a global rank lower bound.')
  if not mn[0]:
      Rs=[tuple(mix(Y[k],v) for k,v in enumerate(t)) for t in best]
      f=a.output.with_name(a.output.stem+'-FULL-scheme.json');render(sh,[t for i,t in enumerate(T) if i not in ids]+Rs,f)
      R['exact_scheme']=str(f)
  with a.output.open('x') as q:json.dump(R,q,indent=2);q.write('\n')
  print(dict(initial=before,best=mn),flush=True)
if __name__=='__main__':main()
