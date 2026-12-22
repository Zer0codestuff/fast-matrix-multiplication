"""A2071: independent exhaustive finite controls for packet-bank update proofs."""
from pathlib import Path
from itertools import product,combinations
from random import Random
from collections import Counter
import json
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def dd(a,b,n):
 z=0
 for i in range(n):
  if a>>i&1:z^=b<<(n*i)
 return z

def rk(x,n):
 return rank([(x>>(n*i))&((1<<n)-1)for i in range(n)])

def project(m,R,C,n,k):
 y=0
 for i,v in enumerate(R):
  a=0
  for j in range(n):
   if v>>j&1:a^=(m>>(n*j))&((1<<n)-1)
  for j,w in enumerate(C):
   y|=((a&w).bit_count()%2)<<(k*i+j)
 return y

def main():
 G=Random(2071);O={}
 # Directly enumerate *all* pointwise-preserving retractions in the
 # coordinate B,C chart, without using the common-complement proof.
 seen=Counter()
 for n in (3,4):
  for k in range(1,n):
   if n==4 and k==3:limit=80
   else:limit=200
   R=[tuple((1<<i)|(w<<(k))for i,w in enumerate(U))
      for U in product(range(1<<(n-k)),repeat=k)]
   for _ in range(limit):
    m=G.randrange(1<<(n*n));r=rk(m,n)
    robot=[(m>>(n*i))&((1<<n)-1)for i in range(n)]
    left_out=rank(robot[k:])
    right_out=rank([x>>k for x in robot])
    u=r-left_out;v=r-right_out;a=max(0,u+v-r)
    m0=min(rk(project(m,X,Y,n,k),k)for X,Y in product(R,repeat=2))
    assert m0==a,(m,n,k,r,u,v,m0,a)
    seen[n,k,a]+=1
 O['projection_minima']=[[list(k),v]for k,v in sorted(seen.items())]
 # Pairwise-disjoint 2D packet marginals in a common 4D physical space;
 # the three slice rays have one dependency. Exhaust all binary 4x4
 # correction matrices, including ranks 2,3,4.
 C=[dd(1,1,4)^dd(2,2,4),dd(4,4,4)^dd(8,8,4),dd(5,6,4)^dd(10,9,4)]
 S=[sum(rk(m^z,4)for m in C)for z in range(1<<16)]
 assert min(S)==6
 O['single_relation_65536_matrix_trial']=dict(minimum=min(S),histogram=dict(Counter(S)))
 # Three singleton packets of opposite dimensions 3, then a richer
 # four/five/six ray family. Require all possible sums of any
 # packet fusion to be rank-tight by independent slice/Koszul witness
 # in the small ambient model; discard any model we cannot certify.
 from fmm_a2018_KW25_binary_full_shell import tensor,compact,test
 relcases=0;direct=0
 for _ in range(20):
  A=G.sample(range(1,8),5);B=G.sample(range(1,8),5);C=G.sample(range(1,8),5)
  H=[[a,b,c]for a,b,c in zip(A,B,C)]
  good=True
  for r in range(2,len(H)+1):
   for I in combinations(H,r):
    T,d=compact(tensor(I))
    if not test(T,d,r):good=False;break
   if not good:break
  if not good:continue
  C0=[dd(b,c,3)for b,c in zip(B,C)];matrices=[dd(x,y,3)for x,y in product(range(1,8),repeat=2)]
  D=[0]*512
  for k in range(512):D[k]=rk(k,3)
  L=[]
  for m in range(1,1<<len(A)):
   x=0
   for i,a in enumerate(A):
    if m>>i&1:x^=a
   if not x:L.append(m)
  for c,d in combinations(L,2):
   for Z,W in product(matrices,repeat=2):
    assert sum(D[m^(Z if c>>i&1 else 0)^(W if d>>i&1 else 0)]for i,m in enumerate(C0))>=len(H)
    relcases+=1
  direct+=1
 O['two_rank_one_small_geometry_controls']=dict(exact_instances=direct,tested=relcases)
 print(O,flush=True)
 with Path('FMM-A2071-KW-update-barrier-adversarial-control-result.json').open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
