"""Bounded constructive search for an exact rank-313 integer lift (integer-coordinate descent)."""
from fmm_a01_extract import *
import numpy as np
from random import Random

def mk_target(sh):
    m,n,p=sh;E=np.zeros((m*n,n*p,p*m),dtype=np.int64)
    for i in range(m):
       for j in range(n):
          for k in range(p):E[i*n+j,j*p+k,k*m+i]=1
    return E

def center(x,q):
    return int((x+q//2)%q-q//2)
def tri(T,q,w=None):
    if w is None:w=T
    return [[np.asarray([center(x.numerator*pow(x.denominator,-1,q),q) for x in v],dtype=np.int64)
             for v in t] for t in w]

def nearby(T,bound):
    from fmm_a26_integral_smith_basis import primitive
    R=[]
    for t in T:
       P=list(map(primitive,t));q=P[0][1]*P[1][1]*P[2][1]
       if q.denominator==1:
           U=[np.asarray(z[0],dtype=np.int64) for z in P];U[2]*=int(q);R.append(U);continue
       B=None
       for i in range(-2,3):
         for j in range(-2,3):
            k=-i-j
            if abs(k)>2:continue
            u=[q*F(3)**i,F(3)**j,F(3)**k]
            V=[[s*x for x in z[0]] for z,s in zip(P,u)]
            def coeff(x):
               c=x.numerator%2
               return c+2*round((x-c)/2)
            W=[tuple(coeff(x) for x in z) for z in V]
            if any(abs(x)>bound for w in W for x in w):continue
            a=1;b=1
            for z,w in zip(V,W):
               a*=sum(x*x for x in w);b*=sum(x*y for x,y in zip(z,w))
            h=(a-2*b,sum(abs(x) for v in W for x in v),W)
            if B is None or h<B:B=h
       assert B is not None
       R.append([np.asarray(w,dtype=np.int64) for w in B[2]])
    return R
def res(T,A):
    E=A.copy()
    for u,v,w in T:
       a,b,c=np.flatnonzero(u),np.flatnonzero(v),np.flatnonzero(w)
       E[np.ix_(a,b,c)]-=np.einsum('i,j,k->ijk',u[a],v[b],w[c])
    return E
def loss(E):
    w=E.ravel()
    return int(w@w),int(np.count_nonzero(w)),int(np.abs(w).max())
def clone(T):return [[u.copy() for u in t] for t in T]
def update(E,t,k,d,bound):
   a,b=[j for j in range(3) if j!=k]
   X=np.moveaxis(E,k,0)
   i,j=np.flatnonzero(t[a]),np.flatnonzero(t[b])
   U=np.outer(t[a][i],t[b][j]);sq=int(U.ravel()@U.ravel());assert sq
   J=X[:,i[:,None],j]
   n=np.einsum('ijk,jk->i',J,U)
   den=sq*d
   z=(n+den//2)//den
   v=t[k]
   Bd=np.maximum(np.abs(v),bound);lower=-((v+Bd)//d);upper=(Bd-v)//d
   z=np.maximum(lower,np.minimum(upper,z))
   # At a tie keep the smaller magnitude.
   diff=n-z*den
   for sign in (-1,1):
      w=z+sign;allow=(w>=lower)&(w<=upper)&(2*diff==sign*den)&(np.abs(v+d*w)<np.abs(v+d*z))
      z=np.where(allow,w,z)
   p=z*d
   if not np.any(p):return 0
   relax=int(np.dot(2*n-sq*p,p));assert relax>=0
   v+=p
   X[:,i[:,None],j]=J-p[:,None,None]*U[None]
   return relax

def kick(T,E,rng,d,bound,count):
    for _ in range(count):
        j=rng.randrange(len(T));k=rng.randrange(3)
        v=T[j][k];h=rng.randrange(len(v))
        e=rng.choice((-1,1))*d
        if abs(int(v[h])+e)>bound:e=-e
        if abs(int(v[h])+e)>bound:continue
        v[h]+=e
        a,b=[j for j in range(3) if j!=k];u,w=T[j][a],T[j][b]
        X=np.moveaxis(E,k,0);H=np.flatnonzero(u);I=np.flatnonzero(w)
        X[h][np.ix_(H,I)]-=e*np.outer(u[H],w[I])
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--seconds',type=int,default=50);p.add_argument('--stride',type=int,default=2)
  p.add_argument('--near',action='store_true');p.add_argument('--bound',type=int,default=6);p.add_argument('--seed',type=int,default=193743)
  a=p.parse_args()
  sh,T=data(a.input)
  A=mk_target(sh);D=nearby(T,a.bound) if a.near else tri(T,4);rng=Random(a.seed)
  E=res(D,A);best=clone(D);before=loss(E);mn=before;h=[];no=0;z=0;q=time.monotonic()
  assert np.all(E%a.stride==0)
  while time.monotonic()-q<a.seconds and mn[0]:
     order=list(range(len(D)));rng.shuffle(order);delta=0
     for i in order:
         axes=[0,1,2];rng.shuffle(axes)
         for k in axes:delta+=update(E,D[i],k,a.stride,a.bound)
     v=loss(E);z+=1
     if v<mn:
        mn=v;best=clone(D);h.append([z,*mn]);no=0
        print('better',z,mn,flush=True)
     else:no+=1
     if not delta or no>=5:
        D=clone(best);E=res(D,A)
        kick(D,E,rng,a.stride,a.bound,rng.choice([2,4,8,12,24,44]));no=0
  E=res(best,A);assert loss(E)==mn
  R=dict(format=sh,rank=len(T),stride=a.stride,near=a.near,coefficient_bound=a.bound,sweeps=z,
      initial_residual=before,best_exact_residual=mn,improvements=h,
      scope='Exact residual computation in a bounded integer-coordinate search. Nonzero residual is not a rank obstruction.')
  if not mn[0]:
      from fmm_a03_targeted_flips import render
      name=a.output.with_name(a.output.stem+'-EXACT-scheme.json')
      render(sh,[[list(map(int,w)) for w in t] for t in best],name);R['exact_scheme']=str(name)
  with a.output.open('x') as q:json.dump(R,q,indent=2);q.write('\n')
  print(dict(sweeps=z,initial=before,best=mn),flush=True)
if __name__=='__main__':main()
