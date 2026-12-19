"""Lossless one-flip merge test, and targeted exact two-flip search at full even n."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,combinations
from fractions import Fraction as F
from functools import lru_cache as memo
from math import gcd,lcm
from random import Random
import json,sys,time
from scout_LITA_zero_diagonal_profiles import data
from five_cut_transport import construct,ROOT,labels
P=Path(__file__).parent
@memo(100000)
def norm(V):
    if not V:return F(0),()
    d=lcm(*(x.denominator for _,x in V))
    R=[(i,int(x*d))for i,x in V if x];g=gcd(*(a for i,a in R))
    if not g:return F(0),()
    if R[0][1]<0:g=-g
    return F(g,d),tuple((i,a//g)for i,a in R)
def plus(A,B,b):
    D=dict(A)
    for i,c in B:D[i]=D.get(i,0)+b*c
    return norm(tuple(sorted((i,x)for i,x in D.items()if x)))
@memo(100000)
def line(A,B,C):
    if C==A or C==B:return None
    d=dict(A);e=dict(B);f=dict(C);j=f.keys().__iter__().__next__();s=f[j];p=d.get(j,0);q=e.get(j,0)
    z=None
    for i in d.keys()|e.keys()|f.keys():
       u=d.get(i,0)*s-f.get(i,0)*p;v=e.get(i,0)*s-f.get(i,0)*q
       if v:
           if z is None:z=F(-u,v)
           elif u+z*v:return None
       elif u:return None
    return z if z else None
def run(n,deep):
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
   A=[None]+[{tuple(t[k]for k in (1,2,3)if k!=j):i for i,t in enumerate(T)}for j in (1,2,3)]
   assert all(len(q)==len(T)for q in A[1:])
   def changed(b,j,z,S):
      i,h=b;k,l=j%3+1,(j+1)%3+1
      U,V=list(S.get(i,T[i])),list(S.get(h,T[h]))
      assert U[j]==V[j] and U[k]!=V[k] and U[l]!=V[l]
      u,U[k]=plus(U[k],V[k],z)
      v,V[l]=plus(V[l],U[l],-z*U[0]/V[0])
      assert u and v
      U[0]*=u;V[0]*=v
      return S|{i:tuple(U),h:tuple(V)}
   def getf(j,x,S):
      return tuple(h for h in M[j].get(x,())if h not in S)+tuple(h for h,Y in S.items()if x==Y[j])
   def tests(i,h,j,S):
      U,V=S.get(i,T[i]),S.get(h,T[h]);k,l=j%3+1,(j+1)%3+1
      if U[j]!=V[j] or U[k]==V[k] or U[l]==V[l]:return
      for q in getf(l,U[l],S):
         if q in (i,h):continue
         W=S.get(q,T[q]);z=line(U[k],V[k],W[k])
         if z:yield z,(i,q,j)
      for q in getf(k,V[k],S):
         if q in (i,h):continue
         W=S.get(q,T[q]);z=line(V[l],U[l],W[l])
         if z:yield -z*V[0]/U[0],(h,q,j)
   def save(H,F0,S):
      # Independently replay the two-stage exact change on all affected
      # summands; no claim based just on "matching" normalized factors.
      from collections import defaultdict
      J=defaultdict(F)
      for s in S:
          a,*U=T[s];b,*V=S[s]
          for x,X in ((a,U),(-b,V)):
              for Q in product(*X):
                   (i,c),(j,d),(k,e)=Q;J[i,j,k]+=x*c*d*e
      assert not any(J.values())
      i,h,j=F0
      assert all(S.get(i,T[i])[m]==S.get(h,T[h])[m]for m in (1,2,3)if m!=j)
      J=dict(n=n,start=len(T),after=len(T)-1,steps=[list(x)for x in H],merge=F0,tags=[K[i],K[h]],changed=[(k,str(s),*x)for k,(s,*x)in S.items()])
      (P/f'E97-EVEN-GLOBAL-FLIPS-n{n}-EXACT.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k!='changed'},flush=True)
   B=[];tm=time.perf_counter()
   for j in (1,2,3):
      for Z in M[j].values():
         if len(Z)!=2:continue
         for i,h in (Z,Z[::-1]):
            B.append((i,h,j))
            for z,G in tests(i,h,j,{}):
               S=changed((i,h),j,z,{});save([(i,h,j,str(z))],G,S);return
   print('all directed single flips tested',len(B),flush=True)
   if not deep:return
   zs=[F(-2),F(-1),F(-1,2),F(1,2),F(1),F(2)]
   for h0,(i,h,j) in enumerate(B):
      for z in zs:
         S=changed((i,h),j,z,{});C=set()
         for q,X in S.items():
            for a in (1,2,3):
               for r in getf(a,X[a],S):
                   if r==q:continue
                   C.update(((q,r,a),(r,q,a)))
                   Y=S.get(r,T[r])
                   for b in (1,2,3):
                       if b==a:continue
                       for w in getf(b,Y[b],S):
                           if w!=r:C.update(((r,w,b),(w,r,b)))
         for u,v,a in C:
             for z2,G in tests(u,v,a,S):
                 S2=changed((u,v),a,z2,S);save([(i,h,j,str(z)),(u,v,a,str(z2))],G,S2);return
      if h0%400==0:print(h0,'sec',time.perf_counter()-tm,flush=True)
   print('no 2-step gain in tested first amplitudes',len(B)*len(zs),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
