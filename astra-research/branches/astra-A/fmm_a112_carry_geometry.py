"""Equation and tangent-rank strata of the 4-coordinate quadratic lift quotient."""
from fmm_a104_hensel_quotient import *
def main():
  import sys
  src,pr,wit,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(y['ids'] for y in P['atoms'] if y['old_count']==11)
  U,A=mk_compact(T,ids);ds=list(map(len,U));R,d=source(wit);assert d==ds
  A=np.asarray(A,dtype=np.int64);F,info=equations(R,A);assert F
  f=info.pop('f');info.pop('solution_for')
  G,z,E,L=reduce_linear(F);assert G is not None
  a,B,C=G;h=B.shape[1];r=B.shape[0]
  K=np.vstack([B,(C+C.swapaxes(1,2)).reshape(-1,h)])%3
  H=Span();W=[];_,_,_,U0=echelon(K)
  for y in U0:assert H.add(y)
  for u in np.eye(h,dtype=np.int64):
      if H.add(u):W.append(u)
  W=np.asarray(W,dtype=np.int64).T
  c,LL,QQ=restrict(G,np.zeros(h,dtype=np.int64),W)
  M=np.column_stack([c,LL,QQ[:,np.triu_indices(LL.shape[1])[0],np.triu_indices(LL.shape[1])[1]]])
  R0,S,I,_=echelon(M);k=len(I);M=R0[:k]
  N=LL.shape[1];triu=np.triu_indices(N)
  assert M.shape==(k,1+N+N*(N+1)//2)
  Q0=np.zeros((k,N,N),dtype=np.int64);Q0[:,triu[0],triu[1]]=M[:,1+N:]
  hist=Counter();tt=Counter();R=[]
  a0,B0,C0=F
  for x in product(range(3),repeat=N):
     ss=np.asarray(x);qx=(M[:,0]+M[:,1:1+N]@ss+np.einsum('ijk,j,k->i',Q0,ss,ss))%3
     if np.any(qx):continue
     zeta=(z+E@W@ss)%3;assert not np.any(f(zeta))
     rr=rankp((M[:,1:1+N]+np.einsum('ijk,k->ij',Q0+Q0.swapaxes(1,2),ss)).tolist(),3)
     tr=rankp((B0+np.einsum('ijk,k->ij',C0+C0.swapaxes(1,2),zeta)).tolist(),3)
     assert tr==4+rr
     hist[rr]+=1;tt[tr]+=1
     R.append(dict(point=list(x),quotient_gradient_rank=rr,full_kernel_gradient_rank=tr))
  info.update(dict(quotient_dimension=N,quotient_equation_rank=k,quotient_polynomials=M.tolist(),
      quotient_gradient_histogram=hist,full_gradient_histogram=tt,points=R,first_order_linear_rank=4,
      variable_order=['constant']+[f'x{i}' for i in range(N)]+[f'x{i}*x{j}' for i,j in zip(*triu)]))
  with out.open('x') as q:json.dump(info,q,indent=2);q.write('\n')
  print(dict(rank=k,equations=M.tolist(),quotient_gradient_hist=hist,full_gradient_hist=tt),flush=True)
if __name__=='__main__':main()
