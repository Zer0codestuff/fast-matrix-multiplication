"""Finite 3-adic cells for the two affine factors of an elementary rational flip."""
from fmm_a58_witness_guided_flips import *
from random import Random
from math import lcm

def content(x):
    return min((v3(z) for z in x if z),default=10000)

def clear(x,y):
    d=lcm(*(q.denominator for q in x+y))
    return tuple(int(q*d) for q in x),tuple(int(q*d) for q in y)

def cells(pencils,min_s,max_s,depth=12):
    L=[];missed=[]
    for s in range(min_s,max_s+1):
       z=3**s
       H=[clear(tuple(F(t*z) for t in x),tuple(map(F,y))) for x,y in pencils]
       gy=[content(y) for x,y in H]
       def traverse(r,k,w):
         step=3**k;close=True
         for h,c in zip(w,gy):
            if content(h)>=c+k:close=False;break
         if close:
            e=r if 2*r<=step else r-step
            if e==0:e=step
            L.append((s,r,k,e))
            return
         if k>=depth:missed.append((s,r,k));return
         for a in range(3):
            rr=r+a*step
            W=[tuple(z+a*step*t for z,t in zip(h,y)) for h,(x,y) in zip(w,H)]
            traverse(rr,k+1,W)
       if s:
          for r in (1,2):
             traverse(r,1,[tuple(z+r*t for z,t in zip(x,y)) for x,y in H])
       else:traverse(0,0,[x for x,y in H])
    return L,missed

def candidates(T,k,p,q,degree_bound=2):
   i,j=(k+1)%3,(k+2)%3
   U,V=T[p],T[q]
   a,ap=get(U[k]);b,bp=get(U[i])
   c,cp=get(V[k]);d,dp=get(V[i])
   assert a==c
   # With v3(lambda)=-s<0, b+lambda*d has content -s; the first
   # term cannot stay above degree -bound unless s<=bound+val(ap*bp*C_p).
   cq,cs=get(U[j]);min0=val(ap*bp*cs)
   smax=max(0,min(5,degree_bound+min0))
   L,F0=cells([(b,d),(sc(V[j],cp*dp),sc(U[j],-ap*bp))],0,smax)
   R={F(e,3**s) for s,r,k,e in L}
   # At most two centered integer reps in the exceptional zero-residue cell.
   R.update(F(-e,3**s) for s,r,k,e in L if not r)
   return sorted(R),F0

def test():
    R=Random(81371);N=0
    for _ in range(160):
       P=[(tuple(F(R.randint(-29,29),3**R.randrange(3)) for _ in range(5)),
           tuple(F(R.randint(-29,29),3**R.randrange(3)) for _ in range(5))) for j in range(2)]
       L,F0=cells(P,0,3);assert not F0
       def signature(s,t):
          Z=[]
          for x,y in P:
            w=add(x,y,b=F(t,3**s)); a,scale=primitive(w)
            sg=1 if scale>0 else -1
            q0=abs(scale);e=val(q0);unit=q0/F(3)**e
            Z.append((e,tuple(x0*sg*int(unit.numerator*pow(unit.denominator,-1,3))%3 for x0 in a)))
          return Z
       for s in range(4):
          for j in range(12):
            z=R.randint(-2000,2000)
            if s and z%3==0:continue
            u=[e for t,r,k,e in L if t==s and (z-r)%3**k==0]
            assert len(u)==1 and signature(s,z)==signature(s,u[0]);N+=1
    return N
if __name__=='__main__':print('exact pencil-cell agreement',test())
