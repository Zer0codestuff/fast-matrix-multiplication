"""Full even square, exact lower rank modular marked-orbit pair kernels."""
from pathlib import Path
import sys,json
from scout_LITA_diagonal_pair_kernels import prepare,rank,P as PRIME
from math import gcd
P=Path(__file__).parent
def run(d):
   A,K=prepare(d,());D=[]
   # For cube representatives the anchored D may migrate slot under the
   # oriented cyclic ordering. Strip the nonzero per-axis weights so the
   # equivariant domain can genuinely use unscaled permutation of tags.
   A=[tuple(tuple((i,c*pow((2-d if h==d else 1)%PRIME,-1,PRIME)%PRIME)for i,c in W)
            for h,W in zip(V,R,strict=True)) if t=='triangle_cube' else tuple(R)
      for (t,V,b),R in zip(K,A,strict=True)]
   def norm(t,V,b):
      if t=='triangle_cube':V=min(V[i:]+V[:i]for i in range(3))
      return t,V,b
   L={norm(*t):i for i,t in enumerate(K)}
   assert len(L)==len(K)
   M=list(range(2,d-1));n=2*d
   for u in (M[1::-1]+M[2:],M[1:]+M[:1]):
      m=dict(zip(M,u))
      def co(x):return x//d*d+m.get(x%d,x%d)
      def vv(i):return co(i//n)*n+co(i%n)
      for j,(t,V,b) in enumerate(K):
         j0=L[norm(t,tuple(m.get(v,v)for v in V),b)]
         for a in range(3):
            assert tuple(sorted((vv(i),c)for i,c in A[j][a]))==A[j0][a],(t,V,b,j,j0,a)
   print('modular equivariance verified on two generating permutations',flush=True)
   Q=(A,K)
   # All modes cyclic by the construction; mode0 reps at marks=3 suffice.
   for r in range(4):
      R=rank(d,r,0,Q);D.append(R)
      (P/f'E94-EVEN-FULL-PAIR-KERNEL-d{d}.json').write_text(json.dumps(D,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
