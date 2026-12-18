"""Generate exact algebraic product closures instead of isolated LP-priced columns."""
from fmm_a157_dual_priced_product_pool import *
from fmm_a26_integral_smith_basis import primitive

def new_term(vec,s=1):
    if any(not any(v) for v in vec):return None
    W=[]
    for v in vec:
        u,q=primitive(tuple(map(F,v)))
        s*=q
        if max(map(abs,u))>9:return None
        W.append(tuple(map(int,u)))
    if s.denominator!=1 or abs(s)>8:return None
    return tuple(W),int(s)
def score(t,l,sh):
    return sum(int(l[i])*c for i,c in sp(t,sh))
def closure(pool,lam,sh,lim,seed):
    H=[defaultdict(list) for _ in range(3)];J=[defaultdict(list) for _ in range(3)]
    P=[t for t,i in sorted(pool) if i==0]
    for i,(V,z) in enumerate(P):
        for k in range(3):
           a,b=(k+1)%3,(k+2)%3;H[k][(V[a],V[b])].append(i);J[k][V[k]].append(i)
    rng=Random(seed);merges={};shears=[];checks=Counter();L=[]
    for k in range(3):
       for rows in H[k].values():
          for i,j in combinations(rows,2):
             V,s=P[i];W,t=P[j];X=list(V);X[k]=add(V[k],W[k],a=s,b=t);q=new_term(X)
             if q and (q,0) not in pool:
                z=score(q,lam,sh);merges[q]=z;checks['merges_considered']+=1
       for rows in J[k].values():
          for i,j in combinations(rows,2):L.append((k,i,j))
    rng.shuffle(L)
    L=L[:25000]
    for k,i,j in L:
        V,s=P[i];W,t=P[j];a,b=(k+1)%3,(k+2)%3
        if V[a]==W[a] or V[b]==W[b]:continue
        for c in (1,-1,2,-2):
           X=list(V);Y=list(W)
           X[a]=add(V[a],W[a],b=c)
           Y[b]=add(W[b],V[b],a=t,b=-c*s)
           p,q=new_term(X,s),new_term(Y)
           if p is None or q is None or ((p,0) in pool and (q,0) in pool):continue
           z=score(p,lam,sh);w=score(q,lam,sh)
           if max(z,w)<=1000000:continue
           S=tuple(sorted([p,q]));shears.append((max(z,w),z+w,S))
           checks['shear_pairs_considered']+=1
    R={}
    for t,z in sorted(merges.items(),key=lambda x:-x[1])[:lim//3]:
       if z>1000000:R[t]=z;checks['merge_products_kept']+=1
    for z,w,P in sorted(set(shears),reverse=True):
       if len(R)>=lim:break
       for t in P:
          if (t,0) not in pool and t not in R:R[t]=score(t,lam,sh);checks['shear_products_kept']+=1
    return R,dict(checks)
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('output',type=Path);p.add_argument('inputs',nargs='+',type=Path)
  p.add_argument('--lp-seconds',type=int,default=10);p.add_argument('--rounds',type=int,default=5)
  p.add_argument('--limit',type=int,default=450);p.add_argument('--seed',type=int,default=55019)
  a=p.parse_args()
  T=[srcdata(x) for x in a.inputs];sh=T[0][0];assert all(h==sh for h,w in T)
  S=[ pack(w) for h,w in T];pool=set.union(*S);initial=len(pool);M,N,P=sh;D=[M*N,N*P,P*M]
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
     V,stats=closure(pool,lam,sh,a.limit,a.seed+k)
     w['pricing']=stats;w['priced_terms_added']=len(V);w['max_new_dual_price']=max(V.values())/K if V else None
     w['inserted']=[[[list(x) for x in vectors],s,p0] for (vectors,s),p0 in V.items()]
     print('pricing',len(V),stats,w['max_new_dual_price'],flush=True)
     if not V:break
     pool|={(v,0) for v in V}
  with a.output.open('x') as q:json.dump(dict(source_files=[str(x) for x in a.inputs],format=sh,initial_pool=initial,results=R,explicit_scheme=found,
     scope='Finite integer product recombination with paired elementary shear closure and two-shared-factor merges.'),q,indent=2);q.write('\n')
if __name__=='__main__':
    from math import prod
    main()
