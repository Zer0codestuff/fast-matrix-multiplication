"""Complete single-threshold rational paired flags on missing p7 axis; finite span-join search."""
from collections import defaultdict,Counter
from itertools import product
from functools import lru_cache as memo
from fractions import Fraction as F
from flint import fmpq_mat,fmpq
from sympy import Matrix,eye
import json,sys,time,subprocess
from audit_D57_common_group_missing_axis import pricing,Q,A,D,groups,S,R
from audit_D57_common_group_missing_axis_two_shears import exact
p=Q[2]
def fl(L):return fmpq_mat([[fmpq(F(x).numerator,F(x).denominator)for x in r]for r in L]) if L else fmpq_mat(0,p)
def canon(L):
 if not L:return ()
 V,d=fl(L).rref();return tuple(tuple(F(int(V[i,j].numerator),int(V[i,j].denominator))for j in range(p))for i in range(d))
@memo(100000)
def merge(A,B):return canon(tuple(sorted(set(A)|set(B))))
def spaces(raw,cap):
 M=list(map(canon,raw));gen=sorted(set(X for X in M if 0<len(X)<=cap));OI=[()];seen={()};t=time.time()
 for a,X in enumerate(OI):
  if a%1000==0 and a:print('spaces',cap,a,len(OI),time.time()-t,flush=True)
  if len(X)==cap:continue
  for Y in gen:
   if len(Y)+len(X)==0:continue
   Z=merge(X,Y)
   if len(Z)<=cap and Z not in seen:seen.add(Z);OI.append(Z)
 E={}
 for X in OI:
  # Retain ALL same-mask spans: geometry can differ even with equal killed terms.
  m=sum(1<<j for j,Y in enumerate(M)if len(Y)<=len(X)and (not Y or merge(X,Y)==X))
  E.setdefault(m,[]).append(X)
 return E,len(OI)
def left(T):return [tuple(tuple(C.get((i,j),0)for i in range(p))for j in range(Q[0]))for _,_,C in T]
def right(T):return [tuple(tuple(B.get((i,j),0)for j in range(p))for i in range(Q[1]))for _,B,_ in T]
@memo(None)
def annih(X):return Matrix.hstack(*Matrix(X).nullspace())if X else eye(p)
def at(r,a,b,n):
 L,hL=spaces(left(A),p-r);M,hM=spaces(right(A),p-r)
 print('threshold',r,'left/right spans/masks',(hL,len(L)),(hM,len(M)),flush=True)
 km=[(1<<i)|(1<<j)for i,j in groups];N=[(1<<i,1<<j)for i,j in groups]
 pr=pricing(a,b,n);w=n//p;p0,p1,p2=(pr[2*w+i]for i in range(3));L0=list(L);M0=list(M)
 incumbent=next(z for z in json.loads((D/'audit_D57_common_group_missing_axis_shear_result.json').read_text())['cases']if z['width_dims']==[2*a,4*b,n]);inc=incumbent['balanced_optimal_one_shear']
 def reindex(mask):
  return sum(1<<(j+h*len(groups))for j,g in enumerate(groups)for h,k in enumerate(g)if mask>>k&1)
 ask=' '.join(map(str,(len(groups),len(L0),len(M0),p0,p1,p2,inc,*map(reindex,L0),*map(reindex,M0))))+'\n'
 out=subprocess.check_output([str(D/'audit_D57_common_group_threshold_prefilter.run')],input=ask,text=True)
 picks=[tuple(map(int,l.split()))for l in out.splitlines()];print('strict candidate mask pairs',len(picks),'out of',len(L)*len(M),flush=True);k0=0;cells=0
 for value,i,j in picks:
   x,y=L0[i],M0[j];z=x|y;k0+=1
   for u,v in product(L[x],M[y]):
    X=annih(u);Y=annih(v);W=X.T*Y;rows=tuple(W.T.rref()[1])[:r];cells+=1
    if len(rows)<r:continue
    cols=tuple(W.extract(rows,range(Y.cols)).rref()[1]);assert len(cols)==r;Xa=X.extract(range(p),rows);Ya=Y.extract(range(p),cols)
    G=Matrix.hstack(Ya,*Xa.T.nullspace());assert G.det();F0=G.inv();T=[]
    for X0,B,C in A:
     B=Matrix(Q[1],p,lambda i,j:B.get((i,j),0))*G
     C=F0*Matrix(p,Q[0],lambda i,j:C.get((i,j),0))
     T.append((X0,{(i,j):F(str(B[i,j]))for i,j in product(range(Q[1]),range(p))if B[i,j]},{(i,j):F(str(C[i,j]))for i,j in product(range(p),range(Q[0]))if C[i,j]}))
    q0=sum(1<<k for k,(_,B,C) in enumerate(T)if not any(j<r for i,j in B)or not any(i<r for i,j in C));assert z|q0==q0
    F0=Counter((k&q0).bit_count()for k in km);true=F0[0]*p2+F0[1]*p1+F0[2]*p0
    assert true==value
    e=exact(T);d=F(str(G.det()));O=dict(source=S['file'],shape=tuple(sorted((2*a,4*b,n))),orientation=(2*a,4*b,n),tail_wide_count=r,widths=[w+1]*r+[w]*(p-r),rank_Q_exact_at_balanced_widths=true,leaf_histogram={str(2*w+2-i):v for i,v in F0.items()},gauge=[[str(c)for c in h]for h in G.tolist()],det=str(d),mask=q0,outer_coefficients=e,span_counts=[hL,hM],mask_counts=[len(L),len(M),len(picks)],scored_union_masks_before_stop=k0,tested_pairing_cells=cells)
    return O
 return dict(source=S['file'],shape=tuple(sorted((2*a,4*b,n))),orientation=(2*a,4*b,n),tail_wide_count=r,widths=[w+1]*r+[w]*(p-r),rank_Q_exact_at_balanced_widths=inc,incumbent=incumbent,span_counts=[hL,hM],mask_counts=[len(L),len(M),len(picks)],scored_mask_pairs=k0,tested_pairing_cells=cells,all_strict_candidates_excluded=True)
if __name__=='__main__':
 t=time.time();O=[]
 for x in sys.argv[1:]:
  a,b,n=map(int,x.split(','));O.append(at(n%p,a,b,n));print(O[-1],time.time()-t,flush=True)
 (D/'audit_D57_common_group_threshold_flags_result.json').write_text(json.dumps(O,indent=2)+'\n')
