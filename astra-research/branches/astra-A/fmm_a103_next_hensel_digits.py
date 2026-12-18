"""Construct verified mod-27 and higher rank-13 lifts, using coupled previous/current digits."""
from fmm_a99_hensel_quadratic import *
def split(W,ds,r):
    i=np.cumsum([0]+list(ds)*r)
    return [tuple(W[i[u]:i[u+1]] for u in range(j,j+3)) for j in range(0,len(i)-1,3)]
def fixed_columns(R,ds):
    cols=[];s=sum(ds)
    for i,t in enumerate(R):
       z=i*s
       for j,v in enumerate(t):
          h=next(a for a,x in enumerate(v) if x)
          if j<2:assert v[h]==1
          cols.extend(z+a for a in range(len(v)) if j==2 or a!=h)
          z+=len(v)
    return cols
def solve_cached(B,g,I,H,t):
    e=g@t%3;r=len(I)
    if np.any(e[r:]):return None
    x=np.zeros(B.shape[1],dtype=np.int64);x[I]=e[:r]
    return x
def next_step(V,A,cols,J0,H,p,cap,rng):
    ds=A.shape;r=len(V)
    J=jacob(V,ds)[:,cols]
    B=J@H.T;assert not np.any(B%3)
    F=np.column_stack([B//3,J0])
    E,G,I,K=echelon(F)
    D=(A-tensor_v(V)).reshape(-1);assert not np.any(D%p)
    q=solve_cached(E,G,I,K,D//p%3)
    if q is None:return [],len(I)
    W0=np.concatenate([x for t in V for x in t]);ys=[]
    L=[q]
    if len(K):
        for i in range(cap*3):L.append((q+rng.integers(0,3,size=len(K))@K)%3)
    for z in L:
        lw=W0.copy();lw[cols]+=(z[:len(H)]@H)*(p//3)+p*z[len(H):]
        W=split(center(lw,p*3),ds,r)
        assert np.array_equal(tensor_v(W)%(p*3),A%(p*3))
        ys.append(W)
    return ys,len(I)
def key(V):
    w=np.concatenate([x for t in V for x in t])
    return int(np.abs(w).max()),int(np.abs(w).sum()),tuple(w.tolist())
def main():
  import sys
  src,pr,wit,census,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(y['ids'] for y in P['atoms'] if y['old_count']==11)
  U,A=mk_compact(T,ids);ds=list(map(len,U));R,d=source(wit);assert d==ds
  A=np.asarray(A,dtype=np.int64);m=len(R);cols=fixed_columns(R,ds)
  J=jacob(R,ds)[:,cols];B,G,I,H=echelon(J)
  base=np.concatenate([z for t in R for z in t])
  w=solve_cached(B,G,I,H,(A-tensor_v(R)).reshape(-1)//3%3);assert w is not None
  S=base.copy();S[cols]+=3*w
  M=json.loads(census.read_bytes());Q=[];sample_count=0;ledger=[]
  for z in M['mod27_compatible_samples']:
      W=S.copy();W[cols]+=3*(np.asarray(z,dtype=np.int64)@H)
      X=split(W,ds,m);D=(A-tensor_v(X)).reshape(-1)
      assert not np.any(D%9)
      a=solve_cached(B,G,I,H,D//9%3);assert a is not None
      W[cols]+=9*a;Z=split(center(W,27),ds,m)
      assert np.array_equal(tensor_v(Z)%27,A%27)
      Q.append(Z);sample_count+=1
  rng=np.random.default_rng(550471596)
  maxq=27;winner=min(Q,key=key);limit=12
  for p0 in (27,81,243,729,2187,6561):
      H0=[];ct=Counter()
      for t in Q:
         Y,h=next_step(t,A,cols,J,H,p0,limit,rng);ct[h]+=bool(Y)
         H0.extend(Y)
      ledger.append(dict(from_modulus=p0,considered=len(Q),next_liftable=dict(ct),candidate_count=len(H0)))
      if not H0:break
      maxq=p0*3;H0.sort(key=key);Q=[];seen=set()
      winner=H0[0]
      for X in H0:
         a=key(X)[2]
         if a in seen:continue
         seen.add(a);Q.append(X)
         if len(Q)>=limit:break
      if np.array_equal(tensor_v(winner),A):break
      print(maxq,key(winner)[:2],ledger[-1],flush=True)
  coeff=[[list(map(int,x)) for x in t] for t in winner]
  want=np.array_equal(tensor_v(winner),A)
  doc=dict(format=sh,ids=ids,terms=m,gauge_fixed_tangent_rank=len(I),mod27_sample_count=sample_count,
           max_verified_modulus=maxq,exact=bool(want),compact_dimensions=ds,compact_factors=coeff,ledger=ledger)
  assert np.array_equal(tensor_v(winner)%maxq,A%maxq)
  with out.open('x') as q:json.dump(doc,q,indent=2);q.write('\n')
  if want:
     V=[tuple(mix(U[k],q) for k,q in enumerate(t)) for t in winner]
     render(sh,V,out.with_name(out.stem+'-exact-atom.json'))
     if len(V)<=len(ids):
        render(sh,[t for i,t in enumerate(T) if i not in ids]+V,out.with_name(out.stem+'-FULL-scheme.json'))
  print({k:v for k,v in doc.items() if k not in ('compact_factors','ledger')},flush=True)
if __name__=='__main__':main()
