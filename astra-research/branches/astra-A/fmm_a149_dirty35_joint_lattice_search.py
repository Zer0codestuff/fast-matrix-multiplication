"""Joint all-slot integer update in each mode via LLL-reduced pair-product lattices."""
from fmm_a148_dirty35_lll_integer_search import *

def whole_mode(B,A,k,bound,rng,tries=3):
    i,j=[x for x in range(3) if x!=k]
    P=np.asarray([np.outer(t[i],t[j]).reshape(-1) for t in B],dtype=np.int64)
    R0,X0=fmpz_mat(P.tolist()).lll(transform=True)
    R=np.asarray([list(map(int,row)) for row in R0.tolist()],dtype=np.int64)
    X=np.asarray([list(map(int,row)) for row in X0.tolist()],dtype=np.int64)
    assert np.array_equal(X@P,R)
    I=np.any(R,axis=1);R=R[I];X=X[I]
    if not len(R):return 0
    Q,U=np.linalg.qr(R.T.astype(np.float64),mode='reduced')
    assert np.min(np.abs(np.diag(U)))>1e-8
    O=np.asarray([t[k] for t in B],dtype=np.int64).T
    Y=np.moveaxis(A,k,0).reshape(O.shape[0],-1)
    E=Y-O@P;assert not np.any(E%2);J=E//2
    new=O.copy();gain=0
    nrm=np.einsum('ij,ij->i',R,R)
    for z,b in enumerate(J):
        pos=Q.T@b
        want=int(b@b);best=want;winner=None
        for tt in range(tries):
           c=np.zeros(len(R),dtype=np.int64)
           for j0 in range(len(R)-1,-1,-1):
               s=(pos[j0]-U[j0,j0+1:]@c[j0+1:])/U[j0,j0]
               if tt:s+=rng.uniform(-0.49,0.49)
               c[j0]=int(np.rint(s))
           e=b-c@R
           for _ in range(2):
              order=list(range(len(R)));rng.shuffle(order)
              for i0 in order:
                 a=int(e@R[i0]);g=int(nrm[i0]);h=(a+g//2)//g
                 if h:c[i0]+=h;e-=h*R[i0]
           w=O[z]+2*(c@X)
           if np.max(np.abs(w))>bound:continue
           q=int(e@e)
           if q<best:best=q;winner=w
        if winner is not None:new[z]=winner;gain+=4*(want-best)
    if gain:
        for i,t in enumerate(B):t[k]=new[:,i].copy()
    return gain
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('blocks',type=Path);p.add_argument('seed',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--seconds',type=int,default=52);p.add_argument('--bound',type=int,default=20)
  p.add_argument('--seed-value',type=int,default=819993)
  a=p.parse_args()
  sh,T=data(a.input);D=json.loads(a.seed.read_bytes());ids=D['ids']
  Y,W,A=setup(T,ids);rng=Random(a.seed_value)
  B=[[np.asarray(z,dtype=np.int64) for z in v] for v in D['compact_integer_witness']]
  E=res(B,A);best=clone(B);before=loss(E);mn=before;h=[];no=0;z=0;q=time.monotonic()
  assert np.all(E%2==0) and list(before)==D['best_exact_residual']
  print('initial compact',A.shape,mn,flush=True)
  while time.monotonic()-q<a.seconds and mn[0]:
     axes=[0,1,2];rng.shuffle(axes);gain=0
     for k in axes:gain+=whole_mode(B,A,k,a.bound,rng,tries=3)
     E=res(B,A)
     if not gain:
        P=list(range(len(B)));rng.shuffle(P)
        for i in P:
            for k in axes:update(E,B[i],k,2,a.bound)
     v=loss(E);z+=1
     if v<mn:
        mn=v;best=clone(B);h.append([z,*mn]);no=0
        print('better',z,mn,flush=True)
     else:no+=1
     if no>=2:
        B=clone(best);E=res(B,A)
        kick(B,E,rng,2,a.bound,rng.choice([1,3,7,9,12,16]));no=0
  E=res(best,A);assert loss(E)==mn
  R=dict(format=sh,ids=ids,old_count=len(ids),lll_compact_shape=list(A.shape),
      initial_residual=before,best_exact_residual=mn,sweeps=z,improvements=h,
      compact_integer_witness=[[list(map(int,w)) for w in v] for v in best],
      best_mod2_exact=True,scope='Bounded integer lattice search over all slot coefficients in a mode at once. Only zero exact residual is a decomposition.')
  if not mn[0]:
      Rs=[tuple(mix(Y[k],v) for k,v in enumerate(t)) for t in best]
      f=a.output.with_name(a.output.stem+'-FULL-scheme.json');render(sh,[t for i,t in enumerate(T) if i not in ids]+Rs,f)
      R['exact_scheme']=str(f)
  with a.output.open('x') as q:json.dump(R,q,indent=2);q.write('\n')
  print(dict(sweeps=z,initial=before,best=mn),flush=True)
if __name__=='__main__':main()
