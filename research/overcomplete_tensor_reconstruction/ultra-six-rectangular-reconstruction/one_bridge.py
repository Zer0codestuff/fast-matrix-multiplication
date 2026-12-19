#!/usr/bin/env python3
"""First boundary one-sided recovery ambiguity, with all four extras rational."""
from examples import *
def dirs(p):
 return [(1,a,b)for a in range(p)for b in range(p)]+[(0,1,b)for b in range(p)]+[(0,0,1)]
def demo(p):
 pt=dirs(p)
 G1=lambda s:(s[1]*s[2]-s[0]*s[0])%p
 # The restriction to (t,t²,1) is (t-1)(t-2)(t-3)(t-4).
 def G2(s):x,y,z=s;return (y*y-10*x*y+34*x*x+ y*z-50*x*z+24*z*z)%p
 z0={v for v in pt if not G1(v)and not G2(v)}
 expect={canon((a,a*a%p,1),p)for a in (1,2,3,4)}
 assert z0==expect
 # Rank three of the symmetric matrix certifies smoothness.
 i2=pow(2,-1,p)
 assert rank([[34,-5,-25],[-5,1,i2],[-25,i2,24]],p)==3
 F1=[v for v in pt if not G1(v)and G2(v)]
 F2=[v for v in pt if not G2(v)and G1(v)]
 Q=[v for v in pt if G1(v)and G2(v)]
 n=8;m=9;r=11
 for i in range(6389,6400):
  rng=random.Random(i)
  a=rng.sample(F1,5)+rng.sample(F2,5)+[rng.choice(Q)]
  rest=[j for j in range(r)if j not in (0,5)]
  b=[[int(j==s)for s in rest]for j in range(r)]
  for l in (0,5):
   b[l]=[(-sum(b[j][h]for j in range(l+1,l+5))-b[10][h])%p for h in range(m)]
  c=[[0]*n for _ in range(r)];J=list(range(r));rng.shuffle(J)
  if any(rank([a[j]for j in J[t:t+3]],p)!=3 for t in (0,3,6)):continue
  for s in range(3):
   i0,i1,i2=J[3*s:3*s+3];c[i0][2*s]=c[i1][2*s+1]=c[i2][2*s]=c[i2][2*s+1]=1
  c[J[9]][6]=c[J[10]][7]=1
  T=[[[sum(x[h]*y[i]*z[j]for x,y,z in zip(a,b,c))%p for j in range(n)]for i in range(m)]for h in range(3)]
  f,_=find(T,m,n,p,r)
  assert len(f)==r+4 and set(f)-set(a)==z0 and all(len(x)==1 for x in f.values())
  return {"p":p,"shape":[3,m,n],"r":r,"projective_directions_checked":len(pt),"original":r,"extra":sorted(z0),"extra_count":4,"full_projective_incidence":len(f)}
 raise RuntimeError("no transverse witness")
if __name__=="__main__":print(json.dumps([demo(p)for p in (31,43,61)],indent=2))
