"""Lossless four-term two-shared-factor pencil search; determinant screening."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,combinations
from fractions import Fraction as F
import json,sys,time
import numpy as np
from sympy import Matrix,diag,Poly,symbols,zeros
from five_cut_transport import construct,ROOT,labels
from E97_even_full_global_flips import norm
B=Path(__file__).parent
P=65521
def run(n,phase):
   U=construct.read_lita(ROOT/'.local/ref/lita.py');U._check_dimension=lambda n:None
   S=U._Lift(n);T=[tuple(R) for V in (U._triangles,U._ordinary_edges,U._boundary_edges,U._center) for R in V(S)]
   K=labels(n//2);assert len(K)==len(T)
   def vec(r):
      g,W=norm(tuple(sorted(r.numerators.items())))
      return g/r.denominator,W
   T=[tuple(vec(x)for x in V)for V in T]
   T=[(a[0]*b[0]*c[0],a[1],b[1],c[1])for a,b,c in T]
   M=defaultdict(list);k,l=phase%3+1,(phase+1)%3+1
   for h,X in enumerate(T):M[X[phase]].append(h)
   G=[g for g in M.values()if len(g)==2];assert max(map(len,M.values()))==2
   rg=np.random.default_rng(411870);H=rg.integers(1,P,(n*n,4),dtype=np.int64)
   def Q(j):
      X=np.array([[[sum((int(H[u,k])*a)%P for u,a in T[i][j])%P for k in range(4)]for i in g]for g in G],dtype=np.int64)
      Y=np.array([(X[:,0,a]*X[:,1,b]-X[:,0,b]*X[:,1,a])%P for a,b in combinations(range(4),2)],dtype=np.int64).T
      return Y,(Y[:,::-1]*[1,-1,1,1,-1,1])%P
   Y,Ye=Q(k);Z,Ze=Q(l)
   best=Counter();tm=time.perf_counter();z0=symbols('z')
   def get(J,j):
      V=[dict(T[i][j])for i in J]
      S=sorted(set().union(*(set(W)for W in V)))
      T0=Matrix([[w.get(s,0)for w in V]for s in S])
      i0=list(T0.T.rref()[1]);return T0[i0,:]
   for i in range(len(G)):
      V=np.flatnonzero((((Y@Ye[i,:])%P)==0)&(((Z@Ze[i,:])%P)==0));V=V[V>i]
      best['mod short']+=len(V)
      for j in V:
         J=G[i]+G[j];A,C=get(J,k),get(J,l)
         if A.rows>3 or C.rows>3:continue
         spec=(A.rows,C.rows);best[str(spec)]+=1
         R=A[:,:2]*diag(*(T[u][0]for u in J[:2]))*C[:,:2].T
         S=A[:,2:]*diag(*(T[u][0]for u in J[2:]))*C[:,2:].T
         save=False;diagotype=None
         if min(spec)<=2: save=True;diagotype='2x2x3 rational hyperplane'
         else:
            assert spec==(3,3)
            for x in (0,1,-1,2,-2):
               I=R+x*S
               if not I.det():continue
               V0=S*I.inv();Y0=V0.eigenvects()
               save=all(v.is_Rational for v,m,W in Y0)and sum(len(W)for v,m,W in Y0)==3
               diagotype=[(str(v),m,len(W))for v,m,W in Y0]
               break
            else:diagotype='singular pencil'
         if save:
            D=dict(n=n,before=len(T),after=len(T)-1,tags=[K[j]for j in J],ids=J,phase=phase,shape=(2,*spec),R=[[str(x)for x in q]for q in R.tolist()],S=[[str(x)for x in q]for q in S.tolist()],eigen=diagotype)
            (B/f'F02-EVEN-FULL-PENCILS-n{n}-EXACT.json').write_text(json.dumps(D,indent=2)+'\n');print(D,flush=True);return
         best[str(diagotype)]+=1
   D=dict(n=n,phase=phase,tested=len(G)*(len(G)-1)//2,counts=best,seconds=time.perf_counter()-tm)
   (B/f'F02-EVEN-FULL-PENCILS-n{n}-NONE.json').write_text(json.dumps(D,indent=2)+'\n');print(D,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
