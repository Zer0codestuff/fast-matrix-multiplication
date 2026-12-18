"""Constructive integer rank<=35 search in LLL-reduced compact dirty factor lattices."""
from fmm_a146_integral_alternating_correction import *
from fmm_a72_principal_block_slice import mk_compact,coord,primitive,mix,render
from math import lcm
from flint import fmpz_mat
def setup(T,ids):
    U,A=mk_compact(T,ids)
    V=[]
    for u in U:
       L=[list(map(int,r)) for r in fmpz_mat([[int(x) for x in z] for z in u]).lll().tolist()]
       assert all(all(x.denominator==1 for x in coord(u,v)) for v in L)
       assert all(all(x.denominator==1 for x in coord(L,v)) for v in u)
       V.append(L)
    W=[]
    for i in ids:
       P=list(map(primitive,T[i]));q=P[0][1]*P[1][1]*P[2][1]
       R=[coord(V[k],Pr[0]) for k,Pr in enumerate(P)]
       assert all(all(x.denominator==1 for x in z) for z in R)
       R[2]=tuple(x*q for x in R[2]);W.append(tuple(R))
    D=list(map(len,V));S=np.zeros(D,dtype=np.int64)
    d=lcm(*(q.denominator for w in W for v in w for q in v))
    for a,b,c in W:
        # only W factor carries the common denominator
        x,y,z=[np.asarray([int(x) for x in p],dtype=np.int64) for p in (a,b,tuple(v*d for v in c))]
        S+=np.einsum('i,j,k->ijk',x,y,z)
    assert np.all(S%d==0)
    return V,W,S//d
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('blocks',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--atom',type=int,default=35);p.add_argument('--seconds',type=int,default=55)
  p.add_argument('--early-mod4',action='store_true');p.add_argument('--bound',type=int,default=20)
  p.add_argument('--seed',type=int,default=193743)
  a=p.parse_args()
  sh,T=data(a.input);D=json.loads(a.blocks.read_bytes());ids=next(y for y in D['all_zero_sum_blocks'] if len(y)==a.atom)
  Y,W,A=setup(T,ids);rng=Random(a.seed)
  B=nearby(W,a.bound)
  E=res(B,A);best=clone(B);before=loss(E);mn=before;h=[];no=0;z=0;q=time.monotonic()
  assert np.all(E%2==0)
  tmax=int(np.abs(A).max());basemax=max(int(np.abs(v).max()) for t in B for v in t)
  print('initial compact',A.shape,tmax,basemax,mn,flush=True)
  d=2
  while time.monotonic()-q<a.seconds and mn[0]:
     order=list(range(len(B)));rng.shuffle(order);delta=0
     for i in order:
         axes=[0,1,2];rng.shuffle(axes)
         for k in axes:delta+=update(E,B[i],k,d,a.bound)
     v=loss(E);z+=1
     if v<mn:
        mn=v;best=clone(B);h.append([z,*mn]);no=0
        if len(h)%8==1 or mn[0]<1000:print('better',z,mn,flush=True)
     else:no+=1
     if not delta or no>=8:
        B=clone(best);E=res(B,A)
        kick(B,E,rng,d,a.bound,rng.choice([1,2,3,5,8,12,16,24]));no=0
  E=res(best,A);assert loss(E)==mn
  R=dict(format=sh,ids=ids,old_count=len(ids),lll_compact_shape=list(A.shape),target_max_entry=tmax,
      initial_residual=before,best_exact_residual=mn,sweeps=z,improvements=h,
      compact_integer_witness=[[list(map(int,w)) for w in v] for v in best],
      best_mod2_exact=True,scope='Bounded integer-coordinate descent in an exact, saturated, LLL-reduced basis; residual zero alone asserts an integral rank construction.')
  if not mn[0]:
      Rs=[tuple(mix(Y[k],v) for k,v in enumerate(t)) for t in best]
      f=a.output.with_name(a.output.stem+'-FULL-scheme.json');render(sh,[t for i,t in enumerate(T) if i not in ids]+Rs,f)
      R['exact_scheme']=str(f)
  with a.output.open('x') as q:json.dump(R,q,indent=2);q.write('\n')
  print(dict(sweeps=z,initial=before,best=mn),flush=True)
if __name__=='__main__':main()
