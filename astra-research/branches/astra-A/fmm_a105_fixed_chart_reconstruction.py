"""Fix smooth p-adic chart coordinates and attempt exact rational reconstruction."""
from fmm_a103_next_hensel_digits import *
from math import isqrt

def tensor_mod(W,p):
    A=0
    for u,v,w in W:
        if p>2**30:u,v,w=[x.astype(object) for x in (u,v,w)]
        A=(A+((u[:,None]*v[None,:])%p)[:,:,None]*w[None,None,:])%p
    if p<2**62:return A.astype(np.int64)
    return A

def rat(x,M):
    bound=isqrt(M//2);x=int(x)%M
    if not x:return F(0)
    a,b=M,x;u,v=0,1
    while b>bound:
       q=a//b;a,b=b,a-q*b;u,v=v,u-q*v
    if not v or abs(v)>bound or gcd(b,v)!=1 or gcd(v,M)!=1:return None
    if (b-v*x)%M:return None
    return F(b,v)

def check_rat(W,p,A):
    V=[tuple(tuple(rat(x,p) for x in z) for z in t) for t in W]
    if any(x is None for t in V for v in t for x in v):return None
    E={}
    for t in V:
       for a,b,c in product(*[[(i,x) for i,x in enumerate(z) if x] for z in t]):
           idx=(a[0],b[0],c[0]);E[idx]=E.get(idx,F(0))+a[1]*b[1]*c[1]
    if any(E.get(m,F(0))!=int(A[m]) for m in product(*[range(n) for n in A.shape])):return None
    return V

def setup(M,V,cols,J0,H,K0):
    J=jacob(V,M.shape)[:,cols];C=J@H.T;assert not np.any(C%3)
    r=len(K0)
    return r
def next_fixed(V,A,cols,J0,H,fix,p):
    J=jacob([tuple(w%9 for w in t) for t in V],A.shape)[:,cols]%9;Q=J@H.T;assert not np.any(Q%3)
    K0=H[:,fix].T;B,G,I,Z=echelon(K0);Z=Z.T
    CH=H.T@Z
    assert not np.any(CH[fix,:]%3)
    Off=CH[fix,:]//3
    free=[j for j in range(len(cols)) if j not in fix]
    D=(Q//3)@Z-J0[:,fix]@Off
    F0=np.column_stack([D,J0[:,free]])
    B,G,I,H0=echelon(F0)
    rhs=((A-tensor_mod(V,p*3))%(p*3)).reshape(-1);assert not np.any(rhs%p)
    q=solve_cached(B,G,I,H0,np.asarray(rhs//p%3,dtype=np.int64))
    if q is None:return None,len(I)
    r=Z.shape[1];t=CH@q[:r]
    W=np.concatenate([x for v in V for x in v]);before=W[np.asarray(cols)[fix]].copy()
    v=np.zeros(len(cols),dtype=np.int64);v[fix]=(-t[fix]//3)%3;v[free]=q[r:]
    if p>2**57:W=W.astype(object);t=t.astype(object);v=v.astype(object)
    D=t*(p//3)
    W[cols]+=D+p*v
    W=center(W,p*3)
    assert np.array_equal(W[np.asarray(cols)[fix]],before)
    X=split(W,A.shape,len(V))
    assert np.array_equal(tensor_mod(X,p*3),(A.astype(object) if p>2**57 else A)%(p*3))
    return X,len(I)

def choose(J,H,G,r,base,limit):
    E=J@H.T;assert not np.any(E%3)
    W=G[r:]@(E//3)%3
    _,_,I,K=echelon(W);Q=H.T@K.T;assert Q.shape[1]==len(K)
    B=Span();S=[]
    for j in sorted(range(len(base)),key=lambda j:(abs(base[j]),-int(j%3==limit),j)):
         if B.add(Q[j]):S.append(j)
         if len(S)==len(K):break
    return S
def main():
  import sys
  src,pr,wit,census,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(y['ids'] for y in P['atoms'] if y['old_count']==11)
  U,A=mk_compact(T,ids);ds=list(map(len,U));R,d=source(wit);assert d==ds
  A=np.asarray(A,dtype=np.int64);m=len(R);cols=fixed_columns(R,ds)
  J=jacob(R,ds)[:,cols];B,G,I,H=echelon(J)
  base=np.concatenate([z for t in R for z in t]);w=solve_cached(B,G,I,H,(A-tensor_v(R)).reshape(-1)//3%3);assert w is not None
  S=base.copy();S[cols]+=3*w;rows=[]
  cen=json.loads(census.read_bytes());winner=None;pbest=0
  top=int(os.environ.get('FMM_HENSEL_END','16'))
  samples=int(os.environ.get('FMM_HENSEL_SAMPLES','48'))
  indices={int(x) for x in os.environ.get('FMM_HENSEL_INDICES','').split(',') if x}
  fixlen=int(os.environ.get('FMM_HENSEL_FIX_MAX','30'))
  for i0,z in enumerate(cen['mod27_compatible_samples']):
      if (indices and i0 not in indices) or (not indices and (i0%4 or i0>=samples)):continue
      W=S.copy();W[cols]+=3*(np.asarray(z,dtype=np.int64)@H)
      C=split(W,ds,m);D=(A-tensor_v(C)).reshape(-1);assert not np.any(D%9)
      u=solve_cached(B,G,I,H,D//9%3);assert u is not None
      W[cols]+=9*u;V=split(center(W,27),ds,m)
      assert np.array_equal(tensor_mod(V,27),A%27)
      C=jacob(V,ds)[:,cols]
      fix=choose(C,H,G,len(I),center(W,27)[cols],i0%3)[:fixlen]
      log=[];p=27;exact=None
      for l in range(3,top):
          V0,h=next_fixed(V,A,cols,J,H,fix,p)
          log.append((p,h,V0 is not None))
          if V0 is None:break
          V=V0;p*=3
          if l>=6:
             exact=check_rat(V,p,A)
             if exact is not None:break
      if p>pbest:pbest=p;winner=V
      row=dict(sample=i0,fixed_indices=fix,max_modulus=p,steps=log,exact_rational=exact is not None)
      records=[*row.items()];rows.append(row)
      print(i0,len(fix),p,bool(exact),flush=True)
      if exact is not None:
          A0=[tuple(mix(U[k],t[k]) for k in range(3)) for t in exact]
          factors=[list(map(primitive,t)) for t in A0]
          coeff=[x[0][1]*x[1][1]*x[2][1] for x in factors]
          row['termwise_integral']=all(a.denominator==1 for a in coeff)
          row['coeff_denom_hist']=Counter(a.denominator for a in coeff)
          render(sh,A0,out.with_name(out.stem+'-exact-atom.json'))
          break
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,terms=m,max_modulus=pbest,
      compact_dimensions=ds,compact_factors=[[list(map(int,x)) for x in t] for t in winner],checks=rows),q,indent=2);q.write('\n')
if __name__=='__main__':main()
