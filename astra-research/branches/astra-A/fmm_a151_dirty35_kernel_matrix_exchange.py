"""Exact affine matrix-lattice search using kernel exchanges, with rigorous sum of matrix ranks."""
from fmm_a150_dirty35_affine_segre import *
from fmm_a26_integral_smith_basis import smith
from collections import defaultdict

def ranks(M):
    return [int(fmpz_mat(w.tolist()).rank()) for w in M]

def relation_pool(B,k):
    A=[list(map(int,t[k])) for t in B]
    Z,U=fmpz_mat(A).lll(transform=True)
    X=[[int(x) for x in v] for w,v in zip(Z.tolist(),U.tolist()) if not any(w)]
    K=[]
    if X:K=[np.asarray([int(x) for x in v],dtype=np.int64) for v in fmpz_mat(X).lll().tolist()]
    H={tuple(x) for x in K}
    for x,y in combinations(K,2):
       for w in (x+y,x-y):
          if np.max(np.abs(w))<=8:H.add(tuple(w))
    # Unit Bezout relation when the short vectors separately miss unit pivots.
    for i in range(len(B)):
       if any(abs(w[i])==1 for w in H):continue
       v=np.zeros(len(B),dtype=np.int64);g=0
       for x in sorted(K,key=lambda x:(abs(x[i]),np.count_nonzero(x))):
          if not x[i]:continue
          from fmm_a26_integral_smith_basis import egcd
          p,a,b=egcd(g,int(x[i]));v=a*v+b*x;g=p
          if g==1:H.add(tuple(v));break
    R=defaultdict(list)
    for x in H:
       for j,v in enumerate(x):
           if v:R[j].append(np.asarray(x,dtype=np.int64))
    for j in R:R[j].sort(key=lambda x:(abs(x[j]),np.count_nonzero(x),np.abs(x).sum(),tuple(x)))
    A=np.asarray(A,dtype=np.int64)
    assert all(not np.any(x@A) for x in H)
    return R
def targets(M,u,v,bound,rng,rc):
    if rc==0:return [M]
    V=[np.outer(u,v),np.zeros_like(M)]
    for s in (1,2):
       x,y=pzero(M,u,v,s,bound,rng);V.append(np.outer(x,y))
    if rc<=4:
        g,X,Y=smith(M.tolist())
        assert len(g)==rc
        V.extend(w*np.outer(x,y) for w,x,y in zip(g,X,Y))
    H={}
    for z in V:H.setdefault(tuple(z.flatten().tolist()),z)
    return list(H.values())
def fit(B,A,k,seconds,bound,rng):
    ds=A.shape;i,j=[q for q in range(3) if q!=k]
    P=np.asarray([u[k] for u in B],dtype=np.int64)
    W=np.moveaxis(A,k,0).reshape(ds[k],-1)
    pool=relation_pool(B,k)
    def trial(s):
       M=solve_affine(B,A,k,s,rng)
       if M is None:return
       return sum(ranks(M)),M
    g=[x for s in (2,1) if (x:=trial(s)) is not None]
    if not g:return dict(axis=k,any_exact_affine=False),None
    cost,M=min(g,key=lambda q:q[0]);base=cost;L=ranks(M);h=[];start=time.monotonic();z=0
    while time.monotonic()-start<seconds:
       Q0=None;order=sorted(range(len(B)),key=lambda i:(-L[i],rng.random()))
       for p in order:
          if L[p]<2 or p not in pool:continue
          for G in targets(M[p],B[p][i],B[p][j],bound,rng,L[p]):
             D=G-M[p]
             for c in pool[p][:20]:
                q=int(c[p])
                if np.any(D%q):continue
                Z=D//q;I=np.flatnonzero(c)
                C=M[I]+c[I,None,None]*Z[None]
                if int(np.max(np.abs(C)))>10000:continue
                l0=sum(L[int(j)] for j in I);ln=ranks(C)
                dif=l0-sum(ln)
                if dif>0 and (Q0 is None or dif>Q0[0]):
                   Q0=(dif,p,I,C,ln)
             if time.monotonic()-start>=seconds:break
          if time.monotonic()-start>=seconds:break
       if Q0 is None:break
       d,p,I,C,ln=Q0;M[I]=C
       assert np.array_equal(P.T@M.reshape(len(B),-1),W)
       for q,r in zip(I,ln):L[int(q)]=r
       z+=1;h.append(dict(step=z,repair_slot=p,affected=I.tolist(),improved=d,
               ranks=sum(L),rank1=L.count(1),rank0=L.count(0)))
       print(k,h[-1],flush=True)
       if sum(L)<=len(B):break
    assert ranks(M)==L
    return dict(axis=k,any_exact_affine=True,start_matrix_rank_sum=base,end_matrix_rank_sum=sum(L),
         unchanged_mode_factor_count=len(B),history=h,rank_histogram=Counter(L)),M
def main():
  import sys
  src,pr,seed,out=map(Path,sys.argv[1:]);sh,T=data(src);D=json.loads(seed.read_bytes());ids=D['ids']
  Y,W,A=setup(T,ids);rng=Random(55019)
  B=[[np.asarray(z,dtype=np.int64) for z in v] for v in D['compact_integer_witness']]
  E=res(B,A);assert list(loss(E))==D['best_exact_residual']
  R=[];best=None
  for k in (0,1,2):
      q,M=fit(B,A,k,18,30,rng);R.append(q);print(q,flush=True)
      if M is not None:
         z=q['end_matrix_rank_sum']
         if best is None or z<best[0]:best=z,k,M
         if z<=len(ids):break
  O=dict(format=sh,ids=ids,results=R,source_residual=list(loss(E)))
  if best:
    n,k,M=best;i,j=[q for q in range(3) if q!=k]
    V=[]
    for q,X in enumerate(M):
       S,L,H=smith(X.tolist())
       for w,u,v in zip(S,L,H):
          t=[None]*3;t[k]=mix(Y[k],B[q][k]);t[i]=mix(Y[i],u);t[j]=sc(mix(Y[j],v),w)
          V.append(tuple(t))
    assert len(V)==n
    f=out.with_name(out.stem+'-exact-dirty-tensor.json');render(sh,V,f)
    O['exact_dirty_rank_upper']=n
    O['explicit_dirty_tensor']=str(f)
    if n<=len(ids):
       f=out.with_name(out.stem+'-FULL-scheme.json');render(sh,[t for i,t in enumerate(T) if i not in ids]+V,f)
       O['explicit_full_scheme']=str(f)
  with out.open('x') as q:json.dump(O,q,indent=2);q.write('\n')
if __name__=='__main__':main()
