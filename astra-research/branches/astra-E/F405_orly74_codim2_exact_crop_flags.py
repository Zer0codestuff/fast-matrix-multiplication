"""Codimension-two left/right flag census, physical crops, and exact pair-space drops."""
from collections import Counter
from itertools import product,combinations
from fractions import Fraction
from flint import fmpq,fmpq_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F299_stock_268_oblique_crop_completion import merge,canonical
from F318_double_axis_crop_full_B_border_completion import put_exact
from F68_block_channel_transfer_scout import check_q
from F175_r45_independent_receiver_atlas import p
from compose_E20_exact_rectangular import pack,permute
import sys,time,json
def space(M):
    X,r=M.rref()
    return tuple(tuple(X[i,j]for j in range(X.ncols()))for i in range(r))
def contains(L,V):
    if not V:return True
    if len(V)>len(L):return False
    if len(V)==len(L):return V==L
    return len(space(fmpq_mat(L+V)))==len(L)
def menu(V):
    one=list(dict.fromkeys(X for X in V if len(X)==1));two=list(dict.fromkeys(X for X in V if len(X)==2))
    E=list(dict.fromkeys([(),*one,*two,*(space(fmpq_mat(U+W))for U,W in combinations(one,2))]))
    E=[(L,sum(1<<g for g,V0 in enumerate(V)if contains(L,V0)))for L in E]
    # Do not dominate smaller forced row spaces: their completions can pair to more opposite spaces.
    return E
def flags(L,R,s):
    I=[tuple(fmpq(i==j)for j in range(s))for i in range(s)]
    for V in combinations(I,2-len(L)):
      X=fmpq_mat(L+V);assert X.nrows()==2
      if X.rank()!=2:continue
      for U in combinations(I,2-len(R)):
          Y=fmpq_mat(R+U).transpose()
          if (X*Y).det():
             P=null(X);F=cols(fmpq_mat([[int(i==j)for j in range(s)]for i in range(s)]),list(range(s)))
             F=fmpq_mat([x+y for x,y in zip(P.tolist(),Y.tolist(),strict=True)])
             assert F.det()
             Q=rows(F.inv(),list(range(s-2)))
             assert Q*Y==fmpq_mat(s-2,2)
             return P,Q
    return None
def make(q,T,axis,U,V):
   a=(axis-1)%3;b=axis;q0=list(q);q0[axis]-=2
   X=[]
   for W in T:
      Z=list(W);Z[a]=Z[a]*U;Z[b]=V*Z[b];X.append([L.entries()for L in Z])
   return tuple(q0),X
def main(path,axis,cap):
  t0=time.perf_counter();q,Z=exported(p.parents[2]/'.local/ref/FastMatrixMultiplication/schemes'/path);T=unpack(q,Z)
  assert check_q(q,T);s=q[axis];n=len(T);a=(axis-1)%3;b=axis
  ML=[space(U[a])for U in T];MR=[space(U[b].transpose())for U in T]
  L0=menu(ML);R0=menu(MR);print('forced flag counts',q,axis,len(L0),len(R0),time.perf_counter()-t0,flush=True)
  possible=[];counts=Counter();seen=set()
  for i,(V,L)in enumerate(L0):
    for j,(W,R)in enumerate(R0):
      # Nondegenerate completion to paired two-spaces iff dimL+dimR-rank(LR)<=2.
      m=(L|R).bit_count()
      if m<max(0,n-80):continue
      r=(fmpq_mat(V)*fmpq_mat(W).transpose()).rank()if V and W else 0
      if len(V)+len(W)-r>2:continue
      counts[m]+=1;possible.append((-m,i,j))
  possible.sort()
  out=[];best=n
  for m,i,j in possible[:cap]:
     F=flags(L0[i][0],R0[j][0],s);assert F is not None
     h=space(F[0].transpose()),space(F[1])
     if h in seen:continue
     seen.add(h)
     w,U=make(q,T,axis,*F);m0=sum(all(any(Y)for Y in X)for X in U)
     L,_=merge(U)
     rec=dict(forced_zero_count=-m,physical_premerge=m0,physical_aftermerge=len(L),left_kernel=[list(map(str,V))for V in L0[i][0]],right_kernel=[list(map(str,V))for V in R0[j][0]])
     if len(L)<best:
       file=f'{"x".join(map(str,w))}_m{len(L)}_Q_F405-codim2-{path.split("/")[-1].split(".")[0]}-{len(out)}.txt.gz'
       sha=put_exact(w,L,file);rec.update(archive=file,raw_sha256=sha);best=len(L);print('BEST',rec,time.perf_counter()-t0,flush=True)
     out.append(rec)
  name=f'F405-CODIM2-CROP-source-{path.split("/")[-1].split(".")[0]}-axis{axis}.json'
  (p/name).write_text(json.dumps(dict(source=path,shape=q,axis=axis,rank=n,forced_pairs_nontrivial=counts,sampled_flags=len(seen),best=best,records=out,
     scope='Complete rational forced-span pairing census for zero factors at a codimension-two crop. Only named paired completions are instantiated for merges and no global lower inferred.',seconds=time.perf_counter()-t0),separators=(',',':'))+'\n')
  print('complete',counts,'best',best,'seconds',time.perf_counter()-t0,flush=True)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
