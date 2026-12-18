"""Alternate exact integer affine slices with rank-one projections on the dirty sum."""
from fmm_a149_dirty35_joint_lattice_search import *
from fmm_a34_force_smith_contact import matinv
from fmm_a83_atom_integral_beam import fact
from math import sqrt

def solve_affine(B,A,k,step,rng):
    dims=A.shape;i,j=[u for u in range(3) if u!=k]
    P=np.asarray([u[k] for u in B],dtype=np.int64)
    P0,T0=fmpz_mat(P.tolist()).lll(transform=True)
    F0=[list(map(int,r)) for r in P0.tolist()]
    C0=[list(map(int,r)) for r in T0.tolist()]
    u=[i for i,x in enumerate(F0) if any(x)];v=[i for i,x in enumerate(F0) if not any(x)]
    F1,T1=fmpz_mat([F0[i] for i in u]).hnf(transform=True)
    R=np.asarray([list(map(int,r)) for r in F1.tolist()],dtype=np.int64)
    Z=fmpz_mat([C0[i] for i in u]);C0a=[[int(x) for x in w] for w in (T1*Z).tolist()]
    K0=[[int(x) for x in w] for w in fmpz_mat([C0[i] for i in v]).lll().tolist()] if v else []
    if any(abs(x)>10**13 for w in C0a+K0 for x in w):return None
    C=np.asarray(C0a,dtype=np.int64);K=np.asarray(K0,dtype=np.int64)
    assert np.array_equal(C@P,R)
    assert not len(K) or not np.any(K@P)
    n=len(R);a,b=dims[i],dims[j]
    E0=np.asarray([np.outer(x[i],x[j]).reshape(-1) for x in B],dtype=np.int64)
    W=np.moveaxis(A,k,0).reshape(dims[k],-1)
    E=W-P.T@E0
    if np.any(E%step):return None
    E=E//step
    # Row projection into the integer HNF lattice.
    from fmm_a75_ranktwo_secant_frontier import Span
    P0=Span(p=65521);J=[]
    for j,w in enumerate(R.T):
        if P0.add(w):J.append(j)
        if len(J)==n:break
    if len(J)!=n:return None
    Q=matinv([list(map(F,r)) for r in R[:,J].T.tolist()])
    d0=lcm(*(x.denominator for r in Q for x in r))
    if d0>2**30:return None
    Q=np.asarray([[int(x*d0) for x in r] for r in Q],dtype=np.int64)
    L=Q@E[J]
    if np.any(L%d0):return None
    L//=d0
    if not np.array_equal(R.T@L,E):return None
    delta=C.T@L
    if len(K):
        Z=fmpz_mat(K.tolist()).lll().tolist();Z=np.asarray([list(map(int,x)) for x in Z],dtype=np.int64)
        Tn,H=np.linalg.qr(Z.T.astype(float),mode='reduced')
        G=-(Tn.T@delta)
        F1=np.zeros((len(Z),G.shape[1]),dtype=np.int64)
        for t in range(len(Z)-1,-1,-1):
           g=(G[t]-H[t,t+1:]@F1[t+1:])/H[t,t]
           if rng.randrange(4)==0:g+=rng.uniform(-0.15,0.15)
           F1[t]=np.rint(g)
        delta+=Z.T@F1
    V=E0+step*delta
    assert np.array_equal(P.T@V,W)
    return V.reshape(len(B),a,b)
def r1norm(M,u,v):
    return int(np.einsum('ij,ij->',M-u[:,None]*v[None,:],M-u[:,None]*v[None,:]))
def pzero(M,u,v,step,bound,rng):
    U=u.copy();V=v.copy();x,y=np.where(np.abs(M)==np.abs(M).max());z=r1norm(M,U,V);best=(U.copy(),V.copy())
    if not z:return U,V
    f=next((x for x in M if np.any(x)),None)
    if f is not None:
        v0,g=fact(f.tolist());p=next(i for i,w in enumerate(v0) if w)
        if np.all(M[:,p]%v0[p]==0):
           u0=M[:,p]//v0[p];v0=np.asarray(v0,dtype=np.int64)
           if np.array_equal(u0[:,None]*v0[None,:],M):
                for s in (-1,1):
                   if not np.any((s*u0-u)%step) and not np.any((s*v0-v)%step):
                      if max(np.abs(u0).max(),np.abs(v0).max())<=bound:return s*u0,s*v0
    A,s,B=np.linalg.svd(M.astype(float),full_matrices=False)
    for it in range(4):
       if it==0:U=u.copy();V=v.copy()
       elif it in (1,2):
          h=1 if it==1 else -1
          U=u+step*np.rint((h*A[:,0]*sqrt(s[0])-u)/step).astype(np.int64)
          V=v+step*np.rint((h*B[0]*sqrt(s[0])-v)/step).astype(np.int64)
       else:U=u.copy();V=v.copy();U[rng.randrange(len(U))]+=step*rng.choice((-1,1))
       for _ in range(4):
          q=int(V@V);assert q
          b=M@V
          G=(b-q*U+q*step//2)//(q*step)
          lo=-((U+bound)//step);hi=(bound-U)//step
          U=U+step*np.maximum(lo,np.minimum(hi,G))
          q=int(U@U);assert q
          b=M.T@U
          G=(b-q*V+q*step//2)//(q*step)
          lo=-((V+bound)//step);hi=(bound-V)//step
          V=V+step*np.maximum(lo,np.minimum(hi,G))
       a=r1norm(M,U,V)
       if a<z:z=a;best=U.copy(),V.copy()
    return best
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('blocks',type=Path);p.add_argument('seed',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--seconds',type=int,default=52);p.add_argument('--bound',type=int,default=20)
  p.add_argument('--seed-value',type=int,default=821993)
  a=p.parse_args()
  sh,T=data(a.input);D=json.loads(a.seed.read_bytes());ids=D['ids']
  Y,W,A=setup(T,ids);rng=Random(a.seed_value)
  B=[[np.asarray(z,dtype=np.int64) for z in v] for v in D['compact_integer_witness']]
  E=res(B,A);best=clone(B);before=loss(E);mn=before;h=[];no=0;z=0;q=time.monotonic();exactfit=0
  assert np.all(E%2==0) and list(before)==D['best_exact_residual']
  print('initial compact',A.shape,mn,flush=True)
  while time.monotonic()-q<a.seconds and mn[0]:
     axes=[0,1,2];rng.shuffle(axes);gain=0;valid=False
     for k in axes:
        M=solve_affine(B,A,k,2,rng)
        if M is None:continue
        valid=True;exactfit+=1
        i,j=[x for x in range(3) if x!=k]
        for t,f in zip(B,M):t[i],t[j]=pzero(f,t[i],t[j],2,a.bound,rng)
        whole_mode(B,A,k,a.bound,rng,tries=3)
     if not valid:
        for k in axes:whole_mode(B,A,k,a.bound,rng,tries=3)
     E=res(B,A)
     P=list(range(len(B)));rng.shuffle(P)
     for i in P:
         for k in axes:update(E,B[i],k,2,a.bound)
     v=loss(E);z+=1
     if v<mn:
        mn=v;best=clone(B);h.append([z,*mn]);no=0;print('better',z,mn,exactfit,flush=True)
     else:no+=1
     if no>=2 or v[0]>3*mn[0]:
        B=clone(best);E=res(B,A);kick(B,E,rng,2,a.bound,rng.choice([1,1,2,3,7,9,12,16]));no=0
  E=res(best,A);assert loss(E)==mn
  R=dict(format=sh,ids=ids,old_count=len(ids),lll_compact_shape=list(A.shape),
      initial_residual=before,best_exact_residual=mn,sweeps=z,improvements=h,
      exact_affine_projection_steps=exactfit,compact_integer_witness=[[list(map(int,w)) for w in v] for v in best],
      best_mod2_exact=True,scope='Alternating exact affine integer slices and rank-one projections. Only zero tensor residual gives a decomposition.')
  if not mn[0]:
      Rs=[tuple(mix(Y[k],v) for k,v in enumerate(t)) for t in best]
      f=a.output.with_name(a.output.stem+'-FULL-scheme.json');render(sh,[t for i,t in enumerate(T) if i not in ids]+Rs,f)
      R['exact_scheme']=str(f)
  with a.output.open('x') as q:json.dump(R,q,indent=2);q.write('\n')
  print(dict(sweeps=z,exact_affine=exactfit,initial=before,best=mn),flush=True)
if __name__=='__main__':main()
