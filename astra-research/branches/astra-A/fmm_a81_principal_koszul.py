"""Finite-field exterior flattenings of global principal atoms and their union."""
from fmm_a76_quotient_rank_metric import *
from math import comb

def koszul(A,k,p):
    Q=rot(A,k);m,n,l=len(Q),len(Q[0]),len(Q[0][0])
    S=list(combinations(range(m),p));L=list(combinations(range(m),p+1));D={I:i for i,I in enumerate(L)}
    Z=np.zeros((len(L)*l,len(S)*n),dtype=np.int64)
    R=np.asarray(Q,dtype=np.int64)
    for j,I in enumerate(S):
       for a in range(m):
          if a in I:continue
          q=D[tuple(sorted((*I,a)))]
          s=(-1)**sum(x<a for x in I)
          Z[q*l:(q+1)*l,j*n:(j+1)*n]=s*R[a].T
    return Z
def direct_rank(M,p):
    A=M.copy()%p;r=0
    for j in range(A.shape[1]):
       z=np.flatnonzero(A[r:,j])
       if not len(z):continue
       k=r+z[0];A[[r,k]]=A[[k,r]]
       h=pow(int(A[r,j]),-1,p)
       A[r+1:]=(A[r+1:]-A[r+1:,j:j+1]*A[r:r+1]*h)%p
       r+=1
       if r==A.shape[0]:break
    return r
def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('blocks',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--atoms',nargs='+',type=int,default=[10,11,14]);p.add_argument('--max-size',type=int,default=610)
  a=p.parse_args()
  sh,T=data(a.input);D=json.loads(a.blocks.read_bytes());rows=[]
  for at in a.atoms:
    ids=next(x for x in D['all_zero_sum_blocks'] if len(x)==at)
    U,A=mk_compact(T,ids);R=[];ds=list(map(len,U))
    for k,m in enumerate(ds):
      n,l=ds[(k+1)%3],ds[(k+2)%3]
      for q in range(1,m-1):
        den=comb(m-1,q)
        d1,d2=l*comb(m,q+1),n*comb(m,q)
        if max(d1,d2)>a.max_size:continue
        ub=(min(d1,d2)+den-1)//den
        if ub<at:continue
        M=koszul(A,k,q);r=direct_rank(M,3)
        assert r==direct_rank(M.T,3)
        r2=direct_rank(M,2)
        row=dict(axis=k,wedge_order=q,shape=list(M.shape),rank_one_cap=den,
                 rank_mod3=r,rank_mod2=r2,rank_lower_mod3=(r+den-1)//den)
        R.append(row)
        print(at,row,flush=True)
    rows.append(dict(atom=at,ids=ids,ambient=ds,rows=R,max=max((x['rank_lower_mod3'] for x in R),default=0)))
  with a.output.open('x') as q:json.dump(dict(format=sh,result=rows),q,indent=2);q.write('\n')
if __name__=='__main__':main()
