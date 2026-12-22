"""Odd-characteristic exact diagonal-helper coefficient replay."""
from itertools import product
from pathlib import Path
import math,json
from replay_reciprocal_polynomial_fiber import prime_poly
HERE=Path(__file__).parent

class Field:
 def __init__(self,p,h):
  self.p=p;self.h=h;self.q=p**h;self.P=prime_poly(p,h)
  self.pw=[p**j for j in range(h)]
  self.D=[tuple((v//x)%p for x in self.pw)for v in range(self.q)]
  self.Z=[[self.enc([(u+v)%p for u,v in zip(A,B,strict=True)])for B in self.D]for A in self.D]
  self.N=[self.enc([(-u)%p for u in A])for A in self.D]
  self.M=[[self.raw(A,B)for B in self.D]for A in self.D]
  self.I=[0]+[P.index(1)for P in self.M[1:]]
 def enc(self,V):return sum(u*v for u,v in zip(self.pw,V,strict=True))
 def raw(self,U,V):
  w=[0]*(2*self.h-1)
  for i,a in enumerate(U):
   for j,b in enumerate(V):w[i+j]+=a*b
  for i in range(len(w)-1,self.h-1,-1):
   for j,c in enumerate(self.P[:-1]):w[i-self.h+j]-=w[i]*c
  return self.enc([u%self.p for u in w[:self.h]])
 def add(self,a,b):return self.Z[a][b]
 def sub(self,a,b):return self.Z[a][self.N[b]]
 def exp(self,x,e):
  v=1
  while e:
   if e&1:v=self.M[v][x]
   x=self.M[x][x];e//=2
  return v
 def mul(self,a,b):return self.M[a][b]
 def dot(self,U,V):
  s=0
  for u,v in zip(U,V,strict=True):s=self.Z[s][self.M[u][v]]
  return s

def run(p,h,a,w):
 F=Field(p,h);q=F.q;s=p**a-1
 E=sorted({(s*j)%(q-1)for j in range(1-w,w)})
 assert (w-1)*s<q-1 and len(E)>=w
 D={F.enc(x)for e in E for x in product(*(range(v+1)for v in F.D[e]))}
 D=sorted(D);assert max(D)<q-1;d=len(D)
 V=[[F.exp(t,e)for e in D]for t in range(q)]
 P={};H=[]
 for t,A in enumerate(V):
  z=A.copy()
  for i,x in enumerate(z):
   x=z[i]
   if not x:continue
   if i in P:z=[F.sub(u,F.mul(x,v))for u,v in zip(z,P[i],strict=True)];continue
   P[i]=[F.mul(F.I[x],v)for v in z];H.append(t);break
 assert len(H)==d
 Q=[t for t in range(q)if t not in H]
 A=[V[t]+[int(i==j)for j in range(d)]for i,t in enumerate(H)]
 for i in range(d):
  j=next(j for j in range(i,d)if A[j][i]);A[i],A[j]=A[j],A[i]
  A[i]=[F.mul(v,F.I[A[i][i]])for v in A[i]]
  for j in range(d):
   if j!=i and A[j][i]:
    f=A[j][i];A[j]=[F.sub(u,F.mul(f,v))for u,v in zip(A[j],A[i],strict=True)]
 assert all(A[i][j]==(i==j)for i,j in product(range(d),repeat=2))
 def weights(t):
  return [F.dot(V[t],[A[i][d+j]for i in range(d)])for j in range(d)]
 W={t:weights(t)for t in Q}
 for t in Q:assert F.dot(W[t],[1]*d)==1
 coeff=0
 for i in Q:
  for p0,p1 in product(range(w),repeat=2):
   def local(t):
    if t==i:return 0
    z=F.sub(t,i)
    return F.mul(F.exp(z,p0*s),F.exp(z,(-(p1*s))%(q-1)))
   LH=[local(t)for t in H]
   for o in Q:
    # Negative W is the data routing in odd characteristic.
    assert F.sub(F.dot(W[o],LH),local(o))==int(p0==p1 and o==i)
    coeff+=1
 return dict(p=p,h=h,q=q,width=w,positive_stride=s,helpers=d,targets=len(Q),
             checked_diagonal_coefficients=coeff)

def main():
 O=[run(3,4,1,10),run(5,3,1,12)]
 for z in O:print(z,flush=True)
 (HERE/'DIGIT-SHADOW-ALL-RICH-POSITIVE-CHARACTERISTICS-REPLAY.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
