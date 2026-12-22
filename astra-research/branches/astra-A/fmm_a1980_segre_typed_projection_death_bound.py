"""A1980. Bound deaths of D1041/46/47 terms under arbitrary paired codim2 maps.
All axis support spaces are independently checked tensor products in 4⊗2.
Double weights charge a unilateral rank1 death by 2, bilateral rank k by k total.
"""
from pathlib import Path
import collections as co,itertools as it,functools as ft,json
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1956_four_anchor_independent_replay import rows,null,dot
from fmm_a1978_D1041_8_to_6_coordinate_frontier import load
@ft.lru_cache(maxsize=200000)
def span(A,n):
 if not A:return ()
 B,r=M(A).rref();return tuple(tuple(B[i,j]for j in range(n))for i in range(r))
def S(A,n):return span(tuple(tuple(r)for r in A),n)
def inter(A,B,n):
 L=null([*null(A,n),*null(B,n)],n)
 return S(L,n)
def parts(v):
 X=[v[i:i+2]for i in range(0,8,2)]
 A=S(zip(*X),4);B=S(X,2)
 return A,B
def prod(A,B):
 return [tuple(x*y for x in v for y in w)for v in A for w in B]
def typed(F,axis,col):
 L=co.Counter();P=co.Counter();Q0=co.Counter();R=co.Counter()
 for T in F:
  z=T[axis];A=tuple(tuple(Q(z[i+j])for j in range(8))for i in range(0,64,8))
  W=S(zip(*A) if col else A,8)
  A=tuple(sum((list(parts(w)[0])for w in W),[]));B=tuple(sum((list(parts(w)[1])for w in W),[]))
  U=S(A,4);V=S(B,2)
  assert S(prod(U,V),8)==W
  dim=(len(U),len(V))
  if dim==(1,1):L[U,V]+=1
  elif dim==(1,2):P[U]+=1
  elif dim==(2,1):Q0[U,V]+=1
  else:assert dim==(2,2);R[U]+=1
 return L,P,Q0,R
def merged(F,sides):
 T=[typed(F,*s)for s in sides]
 return tuple(sum((t[k]for t in T),co.Counter())for k in range(4))
def count(F,sides):
 L,P,Q0,R=merged(F,sides)
 outer_planes=set([U for U,V in Q0])|set(R)
 Pts=set([U for U,V in L])|set(P)
 Pts.update(S([u],4)for U in outer_planes for u in U)
 Pts.update(w for U,V in it.combinations(outer_planes,2)if len(w:=inter(U,V,4))==1)
 ms=set([V for U,V in L]+[V for U,V in Q0]);ps=set([U for U,V in L])|set(P)
 hit={u:{U for U in outer_planes if len(S(u+U,4))==2}for u in Pts}
 outer_max=0;point_max=0;md={}
 w4=max(R.values(),default=0)
 for u in Pts:
  h=hit[u]
  K=sum(w for (U,m),w in Q0.items()if U in h);J=sum(R[U]for U in h)
  outer_max=max(outer_max,2*sum(w for (U,V),w in L.items()if U==u)+2*P[u]+K+J)
  point_max=max(point_max,P[u])
  for m in ms:
   score=2*L[u,m]+P[u]+sum(w for (U,V),w in Q0.items()if U in h and V==m)
   point_max=max(point_max,score)
 # Non-ruling lines contain <=2 rank-one rays, and their outer support
 # dimension >=2, hence at most one Outer4 support plane can contain it.
 nonruling=2*point_max+w4
 # For one fixed inner line m, inspect every plane which can capture two
 # named rays. If only one, its score is bounded by the maximum singleton.
 for m in {*ms,()}:
  T={u:2*L[u,m]+P[u]for u in ps};T={u:w for u,w in T.items()if w}
  A=sum(w for (U,V),w in Q0.items()if V==m);B=max([w for (U,V),w in Q0.items()if V==m]+[0])
  r=max(T.values(),default=0);best=r
  seen=set()
  for a,b in it.combinations(T,2):
   U=S(a+b,4)
   if U in seen:continue
   seen.add(U)
   best=max(best,sum(w for u,w in T.items()if len(S(u+U,4))==2))
  md[m]=[best,A,B,w4,best+A+B+w4]
 inner=max([v[-1]for v in md.values()]+[0])
 return dict(sides=sides,counts=[sum(x.values())for x in(L,P,Q0,R)],outer_points=len(Pts),outer_planes=len(outer_planes),
  nonruling=nonruling,point_max=point_max,fixed_outer=outer_max,fixed_inner=inner,
  inner_detail=max(md.values(),key=lambda x:x[-1]),twice_max=max(outer_max,inner,nonruling))
def main():
 P=Path('../astra-D')
 D=[('D1041',load())]+[(tag,json.loads(P.joinpath(name).read_text())['term_factors'])for tag,name in
     (('D1046','verify-D1046-DPS48-all-ring-336-Eisenstein.json'),('D1047','verify-D1047-DPS48-all-ring-rank336-small-inner-gauges.json'))]
 R=[]
 for tag,F in D:
  assert len(F)==336
  sides=[[(0,True),(2,True)],[(0,False),(1,True)],[(1,False),(2,False)]]
  paired=[count(F,p)for p in sides]
  single=[count(F,[s])for P0 in sides for s in P0]
  a=336-sum(r['twice_max']for r in paired)//2
  b=336-sum(r['twice_max']for r in single)//2
  print(tag,'common per axis',[r['twice_max']for r in paired],a,
        'independent sides',[r['twice_max']for r in single],b,flush=True)
  R.append(dict(tag=tag,paired=paired,single=single,min_common_survivors=a,min_separate_survivors=b))
 with Path('FMM-A1980-segre-typed-projection-death-bound-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
