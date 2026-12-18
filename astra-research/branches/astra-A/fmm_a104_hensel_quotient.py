"""Translation-invariant quotient of the quadratic rank-13 carry."""
from fmm_a102_hensel_packed import *
def main():
  import sys
  src,pr,wit,old,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(y['ids'] for y in P['atoms'] if y['old_count']==11)
  U,A=mk_compact(T,ids);ds=list(map(len,U));R,d=source(wit);assert d==ds
  A=np.asarray(A,dtype=np.int64)
  F,info=equations(R,A);info['terms']=len(R)
  assert F is not None
  f=info.pop('f');info.pop('solution_for')
  G,z,E,L=reduce_linear(F);assert G is not None
  a,B,C=G;h=B.shape[1];r=B.shape[0]
  K=np.vstack([B,(C+C.swapaxes(1,2)).reshape(-1,h)])%3
  H=Span();W=[]
  R0,S,I,U0=echelon(K);assert not np.any(K@U0.T%3)
  for y in U0:assert H.add(y)
  for j,u in enumerate(np.eye(h,dtype=np.int64)):
      if H.add(u):W.append(u)
  W=np.asarray(W,dtype=np.int64).T
  assert len(W.T)+len(U0)==h
  assert W.shape[1]<=11
  N=0;good=[];samples=[];rng=np.random.default_rng(55019)
  for x in product(range(3),repeat=W.shape[1]):
      s=W@np.asarray(x,dtype=np.int64)%3
      if np.any((a+B@s+np.einsum('ijk,j,k->i',C,s,s))%3):continue
      good.append(list(x));st=(z+E@s)%3;assert not np.any(f(st));samples.append(st.tolist())
      for _ in range(3):
          q=(s+rng.integers(0,3,size=len(U0))@U0)%3
          so=(z+E@q)%3;assert not np.any(f(so));samples.append(so.tolist())
  total=len(good)*3**len(U0);old=json.loads(old.read_bytes())
  assert old['total_mod27_compatible_classes']==total
  info.update(dict(free_after_linear=h,translation_dimension=len(U0),quotient_dimension=W.shape[1],
      tested_quotient_size=3**W.shape[1],compatible_quotient_classes=len(good),
      total_compatible=total,agrees_packed=True,quotient_solutions=good,mod27_compatible_samples=samples))
  with out.open('x') as q:json.dump(info,q,indent=2);q.write('\n')
  print({k:v for k,v in info.items() if not isinstance(v,list)},flush=True)
if __name__=='__main__':main()
