"""Generate new integral products from exact-cover LP duals; exact-check any low-rank recombination."""
from fmm_a156_pool_lp_dual import *
from random import Random

def contained(mask,t):
    I=[np.flatnonzero(x) for x in t]
    return all(map(len,I)) and bool(np.all(mask[np.ix_(*I)]))
def improve(lam,M,t,k,bound):
    a,b=[j for j in range(3) if j!=k]
    i,j=np.flatnonzero(t[a]),np.flatnonzero(t[b])
    if not len(i) or not len(j):return t[k]
    L=np.moveaxis(lam,k,0);H=np.moveaxis(M,k,0)
    q=L[:,i[:,None],j]
    ok=np.all(H[:,i[:,None],j],axis=(1,2))
    w=np.einsum('ijk,j,k->i',q,t[a][i],t[b][j])
    h=np.flatnonzero(ok&(w!=0))
    if not len(h):return t[k]
    h=h[np.argsort(-np.abs(w[h]),kind='stable')[:bound]]
    r=np.zeros_like(t[k]);r[h]=np.sign(w[h]).astype(np.int64)
    return r
def tnorm(T):
    U=[];s=1
    for a in T:
       w=next(int(x) for x in a if x);s*=w
       U.append(tuple(int(x)*w for x in a))
    assert abs(s)==1
    return tuple(U),s
def price(lam,mask,pool,sh,seed,attempts,lim,maxsec):
    rng=Random(seed);examples=list(sorted(pool))
    seen={}
    start=time.monotonic()
    for b in range(attempts):
       if time.monotonic()-start>maxsec:break
       (T,s),i=examples[b%len(examples)] if b<len(examples) else rng.choice(examples)
       W=[np.sign(u).astype(np.int64) for u in T];W[0]*=np.sign(s)
       for k in range(3):
          q=np.flatnonzero(W[k])
          if b>0 and len(q)>1 and rng.randrange(3)!=0:
             n=rng.randrange(1,len(q)+1);i=rng.sample(q.tolist(),n)
             V=np.zeros_like(W[k]);V[i]=W[k][i];W[k]=V
       assert contained(mask,W)
       for z in range(6):
          order=[0,1,2];rng.shuffle(order);old=[v.copy() for v in W]
          for k in order:
             a=rng.choice([2,4,6,8,12,16,24,40]) if z<4 else 20
             W[k]=improve(lam,mask,W,k,a)
          if all(np.array_equal(a,b) for a,b in zip(W,old)):break
       key=tnorm(W)
       if (key,0) in pool:continue
       v=int(sum(c*lam.reshape(-1)[j] for j,c in sp(key,sh)))
       if v<=1000000:continue
       assert contained(mask,W)
       seen[key]=v
    # Match the sparse term budget, retaining the strongest integer prices.
    Z=sorted(seen.items(),key=lambda z:(-z[1],sum(sum(bool(x) for x in v) for v in z[0][0]),z[0]))
    return Z[:lim],b+1
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('output',type=Path);p.add_argument('inputs',nargs='+',type=Path)
  p.add_argument('--lp-seconds',type=int,default=10);p.add_argument('--rounds',type=int,default=6)
  p.add_argument('--limit',type=int,default=150);p.add_argument('--seed',type=int,default=4481751)
  a=p.parse_args()
  T=[srcdata(x) for x in a.inputs];sh=T[0][0];assert all(h==sh for h,w in T)
  S=[ pack(w) for h,w in T];pool=set.union(*S);initial=len(pool);M,N,P=sh;D=[M*N,N*P,P*M]
  mask=np.zeros(prod(D),dtype=bool)
  for t,_ in pool:
     for e,z in sp(t,sh):mask[e]=True
  mask=mask.reshape(D)
  R=[];found=None;t=time.monotonic()
  for k in range(a.rounds+1):
     if time.monotonic()-t>=75:break
     C,Z,A,b,keys=matrix_build([pool],sh,False);n=len(Z)
     ans=linprog(np.ones(n),A_eq=A,b_eq=b,bounds=(0,1),options={'time_limit':a.lp_seconds})
     if not ans.success:
        R.append(dict(round=k,status=int(ans.status)));break
     num,K,l,u=quote(A,b,ans);assert K==1000000
     w=dict(round=k,pool=n,lp=float(ans.fun),exact_dual=[num,K],dual_rows=int(np.count_nonzero(l)))
     R.append(w)
     print({**w,'elapsed':time.monotonic()-t},flush=True)
     if ans.fun<=313+1e-8:
        cc=LinearConstraint(A,b,b)
        zz=milp(np.ones(n),integrality=np.ones(n),bounds=Bounds(0,1),constraints=cc,
                options={'time_limit':a.lp_seconds,'mip_rel_gap':0})
        w['integer_status']=int(zz.status)
        w['mip_lower_bound']=getattr(zz,'mip_dual_bound',None)
        w['mip_upper_bound']=float(zz.fun) if zz.fun is not None else None
        if zz.x is not None and zz.fun is not None and round(zz.fun)<=313:
            x=np.rint(zz.x).astype(np.int64);assert np.array_equal(A@x,b)
            f=a.output.with_name(a.output.stem+'-FULL-scheme.json');save_result(sh,C,Z,x,f);found=str(f);break
     if k>=a.rounds:break
     lam=np.zeros(prod(D),dtype=np.int64)
     for x,j in zip(l,keys):lam[j]=x
     V,tries=price(lam.reshape(D),mask,pool,sh,a.seed+k,1000,a.limit,11)
     w['pricing_trials']=tries;w['priced_terms_added']=len(V);w['max_new_dual_price']=V[0][1]/K if V else None
     w['inserted']=[[[list(x) for x in vectors],s,p0] for (vectors,s),p0 in V]
     print('pricing',len(V),w['max_new_dual_price'],flush=True)
     if not V:break
     pool|={(v,0) for v,z in V}
  with a.output.open('x') as q:json.dump(dict(source_files=[str(x) for x in a.inputs],format=sh,initial_pool=initial,results=R,explicit_scheme=found,
     scope='Heuristic construction of new integer rank-one products within an exact support envelope. Exact universal conclusions only concern reported finite product pools.'),q,indent=2);q.write('\n')
if __name__=='__main__':
    from math import prod
    main()
