"""Compact exact certificates for seven prime selectors; no exponential orbit expansion."""
from pathlib import Path
from itertools import product,combinations
from math import gcd,isqrt
import json,sys
from paley import hadamard,rank_extend
P=Path(__file__).parent

def mul27(x,y):
 a=[x//3**i%3 for i in range(3)];b=[y//3**i%3 for i in range(3)];r=[0]*5
 for i,j in product(range(3),repeat=2):r[i+j]+=a[i]*b[j]
 for k in (4,3):r[k-3]+=r[k];r[k-2]+=r[k] # t^3=t+1
 return sum((r[i]%3)*3**i for i in range(3))

def hadamard27():
 q=27;nonzero=set(range(1,27));squares={mul27(x,x)for x in nonzero};assert len(squares)==13
 def sub(a,b):return sum(((a//3**i-b//3**i)%3)*3**i for i in range(3))
 H=[[1]*28]+[[1]+[(0 if i==j else 1 if sub(i,j)in squares else -1)-int(i==j)for j in range(q)]for i in range(q)]
 return H

def in_span(x,B):
 while x:
  k=x.bit_length()-1
  if k not in B:return False
  x^=B[k]
 return True

def build(p,q):
 H=hadamard(q)if q!=27 else hadamard27();m=q+1;h=(m&-m).bit_length()-1;assert h in (2,3) and m//2**h==p
 assert all(sum(x*y for x,y in zip(H[i],H[j]))==m*int(i==j)for i,j in product(range(m),repeat=2))
 C=[sum(1<<i for i in range(m)if H[i][j]<0)for j in range(m)];assert C[0]==0 and len(set(C))==m
 # The binary code containing all sign differences is even (h=2) or doubly even (h=3).
 assert all(x.bit_count()%(2**(h-1))==0 for x in C)
 if h==3:assert all((x&y).bit_count()%2==0 for x,y in combinations(C,2))
 B={}
 for i in range(0,m,p):
  for j in range(i+1,i+p):rank_extend(B,C[i]^C[j])
 # A sign translation stabilizing C must send the zero column into C; testing this list is exhaustive.
 S=[z for z in C if in_span(z,B) and {x^z for x in C}==set(C)];s=len(S);assert s>0 and s&(s-1)==0 and m%s==0
 n=(1<<len(B))//s;N=n;assert n%p!=0
 counts=[];todo=set(C)
 while todo:
  u=min(todo);part={v for v in todo if in_span(u^v,B)};counts.append(len(part));todo-=part
 assert all(g%(p*s)==0 for g in counts)
 return dict(prime=p,paley_q=q,hadamard_order=m,orthogonality_checks=m*m,twopower_removed=2**h,normal_denominator=p,subgroup_dimension=len(B),stabilizer_size=s,context_count=n,variables=[m,n,1],primitive=[1,p,1],calls=m*n//p,coset_ray_multiplicities=sorted(g//s for g in counts),binary_columns=C,subgroup_generators=list(B.values()),stabilizer=S)

if __name__=='__main__':
 L=[build(p,q)for p,q in [(3,11),(5,19),(7,27),(11,43),(13,103),(17,67),(19,151)]];print(json.dumps(L,indent=2))
