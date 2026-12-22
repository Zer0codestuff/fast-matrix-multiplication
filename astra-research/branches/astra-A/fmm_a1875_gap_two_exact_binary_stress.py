"""Finite exact adversarial stress of the general gap-two rigidity lemma."""
import random,itertools as it,json
def rank(V):
 B={}
 for v in V:
  while v:
   p=v.bit_length()-1
   if p not in B:B[p]=v;break
   v^=B[p]
 return len(B)
def vectors(V):
 S=[0]
 for v in V:S.extend([x^v for x in S])
 return S
def dyads(n):
 return [sum((u<<n*j)for j in range(n)if ((v>>j)&1)) for u in range(1,1<<n)for v in range(1,1<<n)]
def cand(W,n,e):
 S=set(vectors(W));P=dyads(n);L={}
 for p in P:
  z=min(p^w for w in S)
  L.setdefault(z,[]).append(p)
 X=sorted(set(L)-{0})
 tried=0;good={}
 for xs in it.combinations(X,e):
  C=set(vectors(xs))
  if len(C)!=(1<<e):continue
  C=tuple(sorted(C))
  if C in good:continue
  Q=[z for c in C for z in L.get(c,[])]
  tried+=1
  if rank(Q)==len(W)+e:good[C]=Q
 return tried,good
def lift(M,n0,n,start=0):
 return sum(1<<((i+start)*n+j+start)for i in range(n0)for j in range(n0)if (M>>(i*n0+j))&1)
def mix(p,n,a):
 return any((p>>(i*n+j))&1 for i in range(n)for j in range(n)if (i<a)!=(j<a))
def main():
 R=[]
 I,N=(9,2)
 W=[lift(x,2,4,0)for x in (I,N)]+[lift(x,2,4,2)for x in (I,N)]
 T,V=cand(W,4,2);assert V and all(not mix(p,4,2) for U in V.values()for p in U)
 R.append(dict(profile='(1,1)',candidates=T,min_spaces=len(V),mixed=0))
 rng=random.Random(1875)
 for j in range(20):
  while True:
   W=rng.sample(range(1,512),3)
   if rank(W)<3:continue
   if cand(W,3,0)[1]or cand(W,3,1)[1]:continue
   T,Y=cand(W,3,2)
   if Y:break
  W=[lift(x,3,4,0)for x in W]+[1<<15]
  T,V=cand(W,4,2);assert V and all(not mix(p,4,3)for U in V.values()for p in U)
  print(j,T,len(V),flush=True)
  R.append(dict(profile='(2,0)',W=W,candidates=T,min_spaces=len(V),mixed=0))
 with open('FMM-A1875-gap-two-exact-binary-stress-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
