"""Finite arithmetic checks for arbitrary-prime characteristic selectors."""
from math import gcd,lcm,isqrt,prod
import json

def prime(x):return x>=2 and all(x%k for k in range(2,isqrt(x)+1))
def factors(x):
 c=set();p=2
 while p*p<=x:
  if x%p==0:c.add(p)
  while x%p==0:x//=p
  p+=1
 if x>1:c.add(x)
 return c

def witnesses(p):
 if p==2:return dict(prime=2,m=4,n=9)
 assert prime(p);base=p-1;step=p*p;k=next(k for k in range(8)if (base+step*k)%8==3);q=base+step*k;stride=step*8
 while not prime(q):q+=stride
 u=(q+1)//4;assert u%p==0 and u%(p*p)!=0;other=factors(u)-{p};r=q+stride
 while not prime(r) or any(r%z!=1 for z in other):r+=stride
 v=(r+1)//4;assert gcd(u,v)==p and q%8==r%8==3
 return dict(prime=p,m=lcm(q+1,r+1),n_power_of_two=max(q,r),paley_primes=[q,r],local_denominators=[u,v])

def subset(S):
 b=prod(S);spec=[witnesses(p)for p in S];m=prod(x['m']for x in spec);assert m%b==0;N=1
 for z in spec:
  p=z['prime'];mod=b//p;n=z['n']%b if 'n'in z else pow(2,z['n_power_of_two'],b)
  pad=((1-n)*pow(p,-1,mod))%mod if mod>1 else 0;assert gcd(n+p*pad,b)==1;N=N*(n+p*pad)%b;z['padding_blocks']=pad;z['inner_residue_after_padding']=int((n+p*pad)%b)
 rep=(-pow(N,-1,b))%b;assert (rep*N+1)%b==0
 return dict(forbidden=sorted(S),primitive_inner_width=b,target_outer_rows=m,inner_after_CRT_modulus_b=N,repetitions_for_sharp_coordinate_premium=rep,additive_coordinate_premium=m//b,individual=spec)
if __name__=='__main__':
 q0,q1=347,811;assert prime(q0) and prime(q1) and q0%8==q1%8==3 and gcd((q0+1)//4,(q1+1)//4)==29;assert lcm(q0+1,q1+1)==2436
 print(json.dumps([dict(explicit_small_paley_pair=[q0,q1],forbidden=29,target_outer_rows=2436,inner_power_of_two=811),*[subset(S)for S in [(29,),(31,),(2,3,29),(5,23,37,43),(2,3,5,7,11,13,17,19,29,101)]]],indent=2))
