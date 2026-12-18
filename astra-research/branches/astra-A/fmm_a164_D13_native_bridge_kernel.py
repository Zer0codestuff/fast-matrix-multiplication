"""Recover the two-dimensional exact D13 coefficient bridge into the native orbit span."""
from fmm_a162_rational_rescaling_pool import *
from fmm_a06_quotient_flip import Elim
from fmm_a26_integral_smith_basis import smith
from fmm_a72_principal_block_slice import coord
from fmm_a73_slice_metric import rankp
from math import gcd,lcm
import numpy as np

def independent(P,sh,p=65521):
    H={};J=[]
    for i,t in enumerate(P):
       v={j:c%p for j,c in sp((t,1),sh) if c%p}
       while v:
          j=min(v)
          if j not in H:
             u=pow(v[j],-1,p);H[j]={k:x*u%p for k,x in v.items()};J.append(i);break
          q=v[j]
          for k,w in H[j].items():
             a=(v.get(k,0)-q*w)%p
             if a:v[k]=a
             elif k in v:del v[k]
    return J

def mat(P,sh):
    W=coefficient_rows(P,sh);n=len(P)
    def row(v):
       w=[0]*n
       for j,k in v:w[j]=k
       return w
    return fmpz_mat([row(v) for v in W])

def scenario(z,Q,sh):
    d0,d1,d2=[sh[k]*sh[(k+1)%3] for k in range(3)]
    A=np.zeros((d0,d1,d2),dtype=np.int64)
    for i,j,k in product(*map(range,sh)):A[i*sh[1]+j,j*sh[2]+k,k*sh[0]+i]=1
    for v,w in zip(Q,z):
       if w%3:
           a,b,c=np.array(v[0],dtype=np.int64),np.array(v[1],dtype=np.int64),np.array(v[2],dtype=np.int64)
           A=(A-int(w%3)*np.einsum('i,j,k->ijk',a,b,c))%3
    return [int(rankp(np.moveaxis(A,k,0).reshape(A.shape[k],-1).tolist(),3)) for k in range(3)]

def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('d13',type=Path);p.add_argument('output',type=Path);p.add_argument('native',nargs='+',type=Path)
  a=p.parse_args()
  sh,T=data(a.d13);U=[primitive_triple(z) for z in T];L=list(z[0] for z in U);d=[u[1] for u in U]
  E=set()
  for f in a.native:
     s,V=srcdata(f);assert s==sh
     E.update(primitive_triple(z)[0] for z in V)
  Q=sorted(E);J=independent(Q,sh);N=[Q[i] for i in J];r=len(J);P=[*N,*L]
  M=mat(P,sh);K,n=M.nullspace();assert n==2
  rows=[tuple(int(K[i,j]) for i in range(len(P))) for j in range(n)]
  z=[r0[r:] for r0 in rows]
  Q0=model([tuple(map(F,v)) for v in z]+[tuple(-F(v) for v in d)])
  assert len(Q0)==1 and Q0[0][-1]
  D=[v/Q0[0][-1] for v in Q0[0][:-1]]
  scale=lcm(*(x.denominator for x in D))
  w=[tuple(int((rows[0][i]*D[0]+rows[1][i]*D[1])*scale) for i in range(len(P)))]
  assert all(F(w[0][r+i],scale)==d[i] for i in range(len(d)))
  # Replace the second direction by a vector with maximum exact zero pattern.
  C=[]
  for t in (0,1):
      ratios=Counter(F(x,q) for x,q in zip(z[t],d))
      for x,k in ratios.items():
          # w has actual scale applied, so compute the unscaled relation directly
          r0=[F(u)-x*F(v,scale) for u,v in zip(rows[t],w[0])]
          if not any(r0[r:]):continue
          l=lcm(*(q.denominator for q in r0));R=tuple(int(u*l) for u in r0);g=gcd(*R)
          R=tuple(u//g for u in R);c=sum(bool(a) for a in R[r:])
          C.append((c,sum(abs(u) for u in R),R))
  n0,hm,rare=min(C);ra=rare[r:]
  g,V,W=smith(list(zip(*z)));assert len(V)==2
  H=list(map(tuple,V))
  events=Counter()
  for a0,b0 in zip(*H):
      if a0 or b0:
         z0=gcd(a0,b0);a1,b1=a0//z0,b0//z0
         if a1<0 or (a1==0 and b1<0):a1,b1=-a1,-b1
         events[a1,b1]+=1
  part=[]
  for x,y in product(range(3),repeat=2):
      h=[x*u+y*v for u,v in zip(*H)]
      # exact field lower bounds for the native residual, independently of scalar magnitude
      part.append(dict(residues=[x,y],native_residual_flattening_mod3=scenario(h,L,sh)))
  out=dict(format=sh,binary_or_rational_input_rank=len(L),native_directions=len(Q),native_basis_rank=r,
      combined_columns=len(P),kernel_dimension=n,full_d13_relation_scale=scale,independent_nonzero_d13_support=n0,
      independent_d13_indices=[i for i,t in enumerate(ra) if t],independent_d13_weights=[(i,u) for i,u in enumerate(ra) if u],
      independent_native_weights=[(J[i],u) for i,u in enumerate(rare[:r]) if u],
      integer_D13_quotient_basis=H,zero_line_multiplicities=sorted([u,v,n] for (u,v),n in events.items()),
      native_residual_scenarios=part)
  with a.output.open('x') as q:json.dump(out,q,indent=2);q.write('\n')
  print({k:v if k not in ('integer_D13_quotient_basis','independent_native_weights','independent_d13_weights') else len(v) for k,v in out.items()},flush=True)
if __name__=='__main__':main()
