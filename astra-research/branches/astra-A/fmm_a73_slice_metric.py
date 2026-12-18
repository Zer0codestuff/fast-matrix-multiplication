"""Finite projective-field rank metric on saturated principal-atom slices."""
from fmm_a72_principal_block_slice import *
import numpy as np

def batch_rank(M,p):
    A=M.copy();d,m,n=A.shape
    r=np.zeros(d,dtype=np.int64)
    R=np.arange(d)
    for j in range(n):
       active=r<m;V=np.where(active[:,None] & (np.arange(m)[None,:]>=r[:,None]),A[:,:,j],0)
       good=(V!=0).any(axis=1)
       I=R[good];G=r[I];H=np.argmax(V!=0,axis=1)[I]
       tmp=A[I,G,:].copy();A[I,G,:]=A[I,H,:];A[I,H,:]=tmp
       a=A[I,G,j];inv=np.asarray([0]+[pow(i,-1,p) for i in range(1,p)])
       B=A[I,G,:]*inv[a,None]%p
       vals=A[I,:,j].copy();vals[np.arange(len(I)),G]=0
       A[I,:,:]=(A[I,:,:]-vals[:,:,None]*B[:,None,:])%p
       A[I,G,:]=B
       r+=good
    return r
def rankp(A,p):
    B={}
    for v in A:
       x=[u%p for u in v]
       for i,r in B.items():
          c=x[i]
          if c:x=[(u-c*w)%p for u,w in zip(x,r)]
       z=next((i for i,w in enumerate(x) if w),None)
       if z is None:continue
       d=pow(x[z],-1,p);B[z]=[u*d%p for u in x]
    return len(B)
def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('blocks',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
  sh,T=data(a.input);D=json.loads(a.blocks.read_bytes());R=[]
  for B in D['optimal_relaxed_partition']:
     ids=B['ids'];Y,A=mk_compact(T,ids);rows=[]
     for k in range(3):
       q=np.asarray(rot(A,k),dtype=np.int64);m,n,p=q.shape
       for prime in (2,3):
         V=np.asarray([([0]*i+[1]+list(z)) for i in range(m) for z in product(range(prime),repeat=m-i-1)],dtype=np.int64)
         L=[]
         for a0 in range(0,len(V),2048):
            P0=V[a0:a0+2048]
            t=(P0@q.reshape(m,-1)).reshape(-1,n,p)%prime
            L.extend(batch_rank(t,prime).tolist())
         assert len(L)==len(V)
         C=[];W=[]
         for t in sorted(range(len(L)),key=L.__getitem__):
            r=V[t].tolist()
            if rankp(C+[r],prime)>len(C):C.append(r);W.append(L[t])
            if len(C)==m:break
         assert all(rankp((np.asarray(v)@q.reshape(m,-1)).reshape(n,p).tolist(),prime)==w for v,w in zip(C,W))
         item=dict(mode=k,prime=prime,projective_points=len(V),minimum_sum=sum(W),
                   weighted_basis=C,weights=W,histogram=Counter(L))
         rows.append(item);print(len(ids),k,prime,item['minimum_sum'],W,flush=True)
     R.append(dict(ids=ids,old_count=len(ids),results=rows))
  with a.out.open('x') as q:json.dump(dict(format=sh,rank=len(T),atoms=R,
      scope='Any integral unimodular basis of slices reduces to an independent projective basis modulo p; rank of each integral slice dominates its residue rank. This is not a tensor-rank lower bound.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
