"""Finite witness search for border rank of the direct-sum 30 moving tensor."""
from fmm_a1856_triple_arbitrary_substitution_charge import *
import math,random, numpy as np
from fmm_a1240_pole_packet_ranks import marginal_pivots
p=65521
def rank(V):
 M=np.asarray(V,dtype=np.int64).copy()%p;i=0
 for j in range(M.shape[1]):
  R=np.flatnonzero(M[i:,j])
  if not R.size:continue
  t=i+int(R[0]);M[[i,t],j:]=M[[t,i],j:]
  M[i,j:]=(M[i,j:]*pow(int(M[i,j]),-1,p))%p
  if i+1<M.shape[0]:M[i+1:,j:]=(M[i+1:,j:]-M[i+1:,j,None]*M[i,None,j:])%p
  i+=1
  if i==M.shape[0]:break
 return i
def mat(T,h,d,q,k,M):
 C=list(it.combinations(range(q),k));B={w:j for j,w in enumerate(it.combinations(range(q),k+1))}
 a,b=(h+1)%3,(h+2)%3
 X=np.zeros((len(B)*d[b],len(C)*d[a]),np.int64)
 for s,z in T.items():
  g=(z.numerator*pow(z.denominator,-1,p))%p
  for i,t in enumerate(M[:,s[h]]):
   if not t:continue
   z0=(int(t)*g)%p
   for j,w in enumerate(C):
    if i not in w:
     u=B[tuple(sorted((*w,i)))];w0=-1 if sum(x<i for x in w)%2 else 1
     X[u*d[b]+s[b],j*d[a]+s[a]]+=w0*z0
 return X
def main():
 S,I,_,_=frame()
 H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 Y=[compact(tensor([S[i]for j in (d,d+3)for i in H[j]]))for d in range(3)]
 R=[];rr=random.Random(1863);h=0
 for q in range(3,10):
  V=[np.array([[rr.randrange(10)for _ in range(d[h])]for _ in range(q)])for T,d in Y]
  for k in range(1,q):
   B=math.comb(q-1,k)
   v=[rank(mat(T,h,d,q,k,M))for (T,d),M in zip(Y,V)]
   z=sum(v);n=(z+B-1)//B
   R.append(dict(q=q,k=k,r=v,capacity=B,total=n,M=[m.tolist()for m in V]))
   print(q,k,v,'width',B,'border lower',n,flush=True)
 with open('FMM-A1863-direct-sum-generic-koszul-result.json','x')as fp:json.dump(R,fp,indent=2)
if __name__=='__main__':main()
