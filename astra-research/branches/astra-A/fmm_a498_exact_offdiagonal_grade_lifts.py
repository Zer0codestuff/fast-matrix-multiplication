"""Exact rank-one dyad lifts of an off-diagonal binary grade; four private equal-sized blocks."""
from itertools import product
import argparse,json,random
from pathlib import Path

def ix(x):
 while x:
  low=x&-x;yield low.bit_length()-1;x^=low

def word(u,w,d):return sum(u<<(d*j)for j in ix(w))

def grade(u,w,k,b):
 D=k*b;M=(1<<b)-1;
 return word(u,w,D)^sum(word(u&(M<<(b*i)),w&(M<<(b*i)),D)for i in range(k))

def block(q,i,j,k,b):
 D=k*b;M=(1<<b)-1
 return [(q>>(D*(b*j+t)+b*i))&M for t in range(b)]

def factor(B):
 u=next((x for x in B if x),0)
 if not u:return 0,0
 if any(x and x!=u for x in B):return None
 return u,sum(1<<j for j,x in enumerate(B)if x)

def lifts(q,k,b):
 D=k*b;M=(1<<b)-1;U=[0]*k;W=[0]*k
 if not q:return [(u<<(b*i),w<<(b*i))for i in range(k)for u,w in product(range(1,1<<b),repeat=2)]
 for i,j in product(range(k),repeat=2):
  B=block(q,i,j,k,b)
  if i==j:
   if any(B):return []
   continue
  F=factor(B)
  if F is None:return []
  u,w=F
  if u:
   if U[i] not in (0,u)or W[j] not in (0,w):return []
   U[i]=u;W[j]=w
 I=[i for i in range(k)if U[i]];J=[j for j in range(k)if W[j]];assert I and J
 u=sum(x<<(b*i)for i,x in enumerate(U));w=sum(x<<(b*i)for i,x in enumerate(W));R={(u,w)};
 if len(J)==1 and J[0]not in I:R.update((u|(x<<(b*J[0])),w)for x in range(1,1<<b))
 if len(I)==1 and I[0]not in J:R.update((u,w|(x<<(b*I[0])))for x in range(1,1<<b))
 return [(u,w)for u,w in sorted(R)if grade(u,w,k,b)==q]

def contacts(u,w,k,b):return tuple(j for j in range(k)if (u>>(b*j))&((1<<b)-1) and (w>>(b*j))&((1<<b)-1))

def main():
 p=argparse.ArgumentParser();p.add_argument('out',type=Path);a=p.parse_args();N=[]
 for k,b in [(2,1),(3,1),(4,1),(2,2),(3,2),(4,2)]:
  D={};
  for u,w in product(range(1,1<<(k*b)),repeat=2):D.setdefault(grade(u,w,k,b),set()).add((u,w))
  for q,Q in D.items():
   R=lifts(q,k,b);assert set(R)==Q;M=[(u,w)for u,w in R if len(contacts(u,w,k,b))>=2];assert not M or len(Q)==1
  N.append(dict(blocks=k,width=b,products=sum(map(len,D.values())),grades=len(D),bridge_grades=sum(any(len(contacts(u,w,k,b))>=2 for u,w in B)for B in D.values())))
 print(N,flush=True)
 with a.out.open('x')as f:json.dump(dict(tests=N,scope='Compares exact off-diagonal grade lift reconstruction against a separate exhaustive enumeration of all ordered nonzero binary private factor pairs. All genuinely bridging grades are unique.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
