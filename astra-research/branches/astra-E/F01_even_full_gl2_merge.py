"""Lossless rank-two packet replacement by full local GL2, not just shears."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,combinations
from fractions import Fraction as F
import json,sys,time
import numpy as np
from five_cut_transport import construct,ROOT,labels
from E97_even_full_global_flips import norm,plus,line
B=Path(__file__).parent
P=65521
def run(n):
   U=construct.read_lita(ROOT/'.local/ref/lita.py');U._check_dimension=lambda n:None
   X=U._Lift(n);T=[tuple(R) for V in (U._triangles,U._ordinary_edges,U._boundary_edges,U._center) for R in V(X)]
   K=labels(n//2);assert len(K)==len(T)
   def vec(r):
      g,W=norm(tuple(sorted(r.numerators.items())))
      return g/r.denominator,W
   T=[tuple(vec(x)for x in V)for V in T]
   T=[(a[0]*b[0]*c[0],a[1],b[1],c[1])for a,b,c in T]
   M=[None]+[defaultdict(list)for _ in range(3)]
   for h,X in enumerate(T):
      for j in (1,2,3):M[j][X[j]].append(h)
   assert max(len(S)for j in (1,2,3)for S in M[j].values())==2
   rg=np.random.default_rng(411870)
   H=rg.integers(1,P,(n*n,7),dtype=np.int64)
   hashed=[None]+[(np.array([[sum((int(H[u,k])*a)%P for u,a in W[j])%P for k in range(7)]for W in T],dtype=np.int64))for j in (1,2,3)]
   def coords(A,B,C):
       if A==C:return F(1),F(0)
       if B==C:return F(0),F(1)
       q=line(A,B,C)
       if not q:return None
       z,W=plus(A,B,q);assert W==C
       return 1/z,q/z
   def slots(u,v,j):
       X=hashed[j];a,b=X[u],X[v]
       for i,h in combinations(range(X.shape[1]),2):
           z=(a[i]*b[h]-a[h]*b[i])%P
           if not z:continue
           Ai=(X[:,i]*b[h]-X[:,h]*b[i])%P;Bi=(a[i]*X[:,h]-a[h]*X[:,i])%P
           sel=np.flatnonzero((((X*z-Ai[:,None]*a-Bi[:,None]*b)%P)==0).all(axis=1));return set(sel.tolist())
       # Never infer nonmembership when the compressed pair degenerates.
       return set(range(len(T)))
   distinct=Counter();tm=time.perf_counter()
   for j in (1,2,3):
       k,l=j%3+1,(j+1)%3+1
       for Z in M[j].values():
          if len(Z)!=2:continue
          i,h=Z;U0,V0=T[i],T[h]
          assert U0[k]!=V0[k] and U0[l]!=V0[l]
          J=slots(i,h,k)&slots(i,h,l)-{i,h}
          distinct['compressed shortlist']+=len(J)
          for w in sorted(J):
              C=T[w];u=coords(U0[k],V0[k],C[k]);v=coords(U0[l],V0[l],C[l])
              if u is None or v is None:continue
              distinct['exact span match']+=1
              q=u[0]*v[0]/U0[0]+u[1]*v[1]/V0[0]
              if not q:continue
              f=1/q;A0=U0[0]-f*u[0]*v[0];A1=-f*u[1]*v[0];B0=-f*u[0]*v[1];B1=V0[0]-f*u[1]*v[1]
              assert A0*B1==A1*B0
              # This exact 2x2 determinant certifies a rank-one residual.
              # The new term f*C[k]*C[l] shares C's two factors and merges.
              rec=dict(n=n,before=len(T),after=len(T)-1,shared_mode=j,old=(i,h,w),tags=(K[i],K[h],K[w]),coords=(list(map(str,u)),list(map(str,v))),f=str(f),remaining=list(map(str,(A0,A1,B0,B1))))
              (B/f'F01-EVEN-FULL-GL2-n{n}-EXACT.json').write_text(json.dumps(rec,indent=2)+'\n')
              print(rec,flush=True);return
   J=dict(n=n,total=len(T),tested=sum(sum(len(G)==2 for G in V.values())for V in M[1:]),counts=distinct,seconds=time.perf_counter()-tm)
   (B/f'F01-EVEN-FULL-GL2-n{n}-NONE.json').write_text(json.dumps(J,indent=2)+'\n');print(J,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
