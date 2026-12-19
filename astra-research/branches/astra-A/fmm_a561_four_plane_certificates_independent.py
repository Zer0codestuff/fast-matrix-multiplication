"""Independent Python replay of wedge bounds and row/column-charge certificates."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import argparse,json,math

def xor(xs):
 x=0
 for a in xs:x^=a
 return x
def ids(x):return [i for i in range(x.bit_length())if x>>i&1]
def reduce(xs):
 B={}
 for x in xs:
  for i,t in sorted(B.items(),reverse=True):
   if x>>i&1:x^=t
  if x:B[x.bit_length()-1]=x
 return B
def remainder(x,B):
 for i,t in sorted(B.items(),reverse=True):
  if x>>i&1:x^=t
 return x
def compact_bit(x,P):return sum(((x>>j)&1)<<i for i,j in enumerate(P))
def tensor(E):
 B=reduce(E);P=[j for j in range(9)if j not in B]
 y=[compact_bit(remainder(1<<p,B),P)for p in range(9)]
 L=[(1<<(2*i+t),y[3*i+j],1<<(2*j+t))for i,j,t in product(range(3),range(3),range(2))if y[3*i+j]]
 d=[6,9-len(B),6]
 Q=[]
 for a in range(3):
  b,c=(a+1)%3,(a+2)%3;M=[0]*(d[b]*d[c])
  for z in L:
   for j,k in product(ids(z[b]),ids(z[c])):M[j*d[c]+k]^=z[a]
  Q.append(sorted(reduce(M)))
 return [tuple(compact_bit(x,P0)for x,P0 in zip(z,Q))for z in L],[len(P0)for P0 in Q]
def wedge(T,D,a,p):
 b,c=(a+1)%3,(a+2)%3
 from0=[sum(1<<j for j in z)for z in combinations(range(D[a]),p)]
 to1={sum(1<<j for j in z):i for i,z in enumerate(combinations(range(D[a]),p+1))}
 M=[0]*(D[c]*len(to1))
 for U in T:
  for e,s in enumerate(from0):
   for j in ids(U[a]&~s):
    k=to1[s|1<<j]
    for w in ids(U[c]):M[k*D[c]+w]^=U[b]<<(e*D[b])
 return len(reduce(M)),math.comb(D[a]-1,p)
def cover_one(T,D,cap):
 a=max(range(3),key=D.__getitem__);b,c=[i for i in range(3)if i!=a]
 R=[xor(sum(t[b]<<(D[b]*j)for j in ids(t[c]))for t in T if t[a]>>i&1)for i in range(D[a])]
 B=reduce(R);n=len(B)
 if n>cap:return [n,0,0]
 if cap>=D[b]*D[c]:return [n,0,1]
 pools={}
 # Enumerate four-bit matrix row masks directly, using "all nonzero rows identical".
 for x in range(1,1<<(D[b]*D[c])):
  g={(x>>(D[b]*j))&((1<<D[b])-1)for j in range(D[c])}-{0}
  if len(g)!=1:continue
  t=remainder(x,B);pools.setdefault(t,[]).append(x)
 assert cap-n in (0,1)
 al=pools.get(0,[]);sites=1
 if len(reduce(al))==cap:return [n,sites,1]
 if cap-n==1:
  for q,Q in pools.items():
   if not q:continue
   sites+=1
   if len(reduce(al+Q))==cap:return [n,sites,1]
 return [n,sites,0]
def main():
 P=argparse.ArgumentParser();P.add_argument('wedge_src',type=Path);P.add_argument('row_src',type=Path);P.add_argument('out',type=Path);p=P.parse_args()
 R=[]
 for l in p.wedge_src.read_text().splitlines():
  if not l.startswith('CLASS '):continue
  i,a,b,c,d,orbit,lb,k,alpha,ct=map(int,l.split()[1:])
  if lb<10:continue
  assert k==-1
  E=[a,b,c,d];T,D=tensor(E);G=None
  for axis,o in product(range(3),(2,1,3,4)):
   if o>=D[axis]-1:continue
   q,s=wedge(T,D,axis,o)
   if q>9*s:G=[axis,o,q,s];break
  assert G,(i,E)
  R.append([i,orbit,'wedge',G])
 for r in json.loads(p.row_src.read_text())['records']:
  if not r['done']:continue
  q=r['certificate'];E=r['E'];i=r['id'];k=q['axis'];x=q['x'];G=[sum(1<<(3*u+b if k==0 else 3*b+u)for u in ids(x))for b in range(3)]
  S,D0=tensor(E);T,D=tensor(E+G);g=D0[k]-D[k];assert g==q['gain']and D==q['dims'];cap=9-g
  if q['result']=='unsat':
   h=cover_one(T,D,cap);assert h[2]==0
  else:
   if max(D)>cap:h=['flatten',max(D)]
   else:
    W=[(a,o,*wedge(T,D,a,o))for a,o in product(range(3),(1,2,3))if o<D[a]-1];h=next((x for x in W if x[2]>cap*x[3]),None);assert h
  R.append([i,r['orbit'],'row',h])
 assert len(set(r[0]for r in R))==len(R)==145
 with p.out.open('x')as f:json.dump(dict(certified=len(R),total=sum(r[1]for r in R),checks=R),f,indent=2);f.write('\n')
 print(len(R),sum(r[1]for r in R),Counter(r[2]for r in R),flush=True)
if __name__=='__main__':main()
