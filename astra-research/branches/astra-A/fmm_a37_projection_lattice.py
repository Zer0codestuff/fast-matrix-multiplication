"""Global fixed-projection 3-adic lattice obstruction."""
from fmm_a26_integral_smith_basis import *
from fmm_a06_quotient_flip import Elim

def kernel(A,p=3):
    n=len(A);base={};deps=[];r=0
    for j,u in enumerate(A):
      z=[x%p for x in u];y=[0]*n;y[j]=1
      for i,(w,v) in base.items():
         if z[i]:
            a=z[i];z=[(x-a*t)%p for x,t in zip(z,w)];y=[(x-a*t)%p for x,t in zip(y,v)]
      h=next((i for i,x in enumerate(z) if x),None)
      if h is None:deps.append(y);continue
      q=pow(z[h],-1,p);base[h]=([x*q%p for x in z],[x*q%p for x in y]);r+=1
    return base,deps,r

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
  sh,T=data(a.input);D=[list(map(primitive,t)) for t in T]; R=[]
  for k in range(3):
     M=[]
     for t in D:
        q=t[0][1]*t[1][1]*t[2][1]
        assert q.denominator in (1,3,9)
        M.append([int(9*q*x) for x in t[k][0]])
     r0,r=rank_parts(M,3,2)
     A=[list(v) for v in zip(*M)]
     B,K,s=kernel(A)
     assert s==r0
     w=[v[0] for _,v in sorted(B.items())]
     X=[]
     for u in K:
       v=[sum(x*y for x,y in zip(row,u)) for row in M]
       assert all(x%3==0 for x in v)
       X.append([x//3%3 for x in v])
     _,_,t=kernel(w+X)
     assert t==r
     R.append(dict(mode=k,projection_rank=len(T),pole_order_two_generators=r0,
                   pole_order_one_generators=r-r0,minimum_new_lattice_directions=r,
                   quotient_log3_order=r+r0))
  ans=dict(format=sh,rank=len(T),obstructions=R,
       scope='Only reparameterizations with the same two-factor rational span. New primitive pair-product directions are counted relative to the Z_3-span of the old primitive pair-product basis.')
  with a.out.open('x') as q:json.dump(ans,q,indent=2);q.write('\n')
  print(ans)
if __name__=='__main__':main()
