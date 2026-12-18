"""Geometry of the rank-two contraction locus of A71's 11-product atom."""
from fmm_a93_atom11_matroid_pairs import *
def main():
  import sys
  src,pr,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(R for R in P['all_zero_sum_blocks'] if len(R)==11)
  U,A=mk_compact(T,ids);k=1;Q,stat=vector_scan(A,k);assert len(Q)==26
  lifts=defaultdict(list)
  for t in Q:lifts[canon(t[0],3)].append(t[0])
  S=np.asarray(rot(A,1),dtype=np.int64);m,n,p=S.shape
  X=np.asarray(list(projvec(m,3)),dtype=np.int64)
  K=(X@S.reshape(m,-1)).reshape(-1,n,p)%3
  R=batch_rank(K,3)
  V={tuple(X[i].tolist()):K[i].tolist() for i in np.flatnonzero(R==2)}
  assert len(V)==26
  def lev(S):
      return frozenset(canon(mix(S,z),3) for z in projvec(len(S),3))
  L2={}
  for x,y in combinations(V,2):
      J=lev([x,y])
      assert len(J)==4
      if J<=V.keys():L2.setdefault(J,[x,y])
  L3={}
  for J,XY in L2.items():
      for z in V.keys()-J:
          L=lev([*XY,z])
          assert len(L)==13
          if L<=V.keys():L3.setdefault(L,[*XY,z])
  def classify_fam(D):
      args=[]
      for X,X0 in D.items():
          Z=[V[w] for w in X];Q0=[v for w in X for v in lifts[w]]
          a=rankp([u for t in Z for u in t],3)
          b=rankp([u for t in Z for u in zip(*t)],3)
          lr=rk_mat(Q0) if Q0 else 0
          args.append(dict(points=len(X),mod3basis=X0,lift_coords=Q0,
                       rational_slice_span=lr,mod3_column_span=a,mod3_row_span=b))
      return args
  col_hist=Counter()
  for A0,D in combinations(V.values(),2):
      col_hist[rankp([*A0,*D],3),rankp([*zip(*A0),*zip(*D)],3)]+=1
  ans=dict(format=sh,ids=ids,mode=k,f3_rank2_lines=len(V),distinct_small_lifts=len([u for u in lifts if lifts[u]]),fully_rank2_planes=classify_fam(L2),
           fully_rank2_3spaces=classify_fam(L3),
           pair_joint_factor_ranks=[(a,b,n) for (a,b),n in sorted(col_hist.items())])
  with out.open('x') as q:json.dump(ans,q,indent=2);q.write('\n')
  print(ans,flush=True)
if __name__=='__main__':main()
