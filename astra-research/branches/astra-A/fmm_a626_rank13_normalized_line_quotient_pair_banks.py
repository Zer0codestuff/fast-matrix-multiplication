"""Common-output-line exact pair banks from differently gauged minimal core algorithms."""
from pathlib import Path
from itertools import product,combinations
import argparse,collections,random,json
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix,xor
from fmm_a486_macro_native_bridge_overlap_algebra import quotient
from fmm_a492_verified_mixed_bridge_seed_generator import coeff
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal

def appl(A,u):return xor(A[i]for i in ix(u))
def inv(A):return tuple(next(u for u in range(1,8)if appl(A,u)==1<<j)for j in range(3))
def trans(A):return tuple(sum((x>>j&1)<<i for i,x in enumerate(A))for j in range(3))
def kron(A,B,z):return xor(sum((A[i])<<(3*q)for q in ix(B[j]))for i,j in product(range(3),repeat=2)if z>>(i+3*j)&1)
def inp(A,z):return xor(sum(1<<(2*j+k)for j in ix(A[i]))for i,k in product(range(3),range(2))if z>>(2*i+k)&1)
def word(u,w):return sum(u<<(6*j)for j in ix(w))
def canon(A):
 B=eliminate(A)
 return tuple(normal(B[k],{j:x for j,x in B.items()if j!=k})for k in sorted(B))
def main():
 P=argparse.ArgumentParser();P.add_argument('source',type=Path);P.add_argument('out',type=Path);P.add_argument('--pairs',type=int,default=128);P.add_argument('--maxdim',type=int,default=23);a=P.parse_args();d=a.source.read_text().splitlines();L=[[tuple(map(int,t.split()))for t in d[1+15*j:1+15*(j+1)]]for j in range(int(d[0]))]
 A=[p for p in product(range(1,8),repeat=3)if rank(p)==3];mp={};xx=[1,17,273]
 for x in xx:
  for U,W in product(A,repeat=2):
   z=kron(U,W,x)
   if z not in mp:
    P0,Q0=inv(U),inv(W);mp[z]=(x,P0,Q0,trans(U),trans(W))
 assert len(mp)==511
 # V word convention matches row-major (rows W-index in kron(A,B) bookkeeping are switched below).
 def vmove(P,Q,v):return kron(Q,P,v)
 T=[(1<<(2*i+t),1<<(3*i+j),1<<(2*j+t))for i,j,t in product(range(3),range(3),range(2))]
 targets={x:coeff([(u,quotient(v,x),w)for u,v,w in T],6,8,6)for x in xx}
 R={x:{}for x in xx};rr=random.Random(626);counts=collections.Counter();caps=[]
 for j,T0 in enumerate(L):
  for z in {v for u,v,w in T0}:
   # mp z returns inversion on the coordinate-lower outer column first.
   x,P0,Q0,UP,WP=mp[z]
   G=[(inp(WP,u),quotient(vmove(Q0,P0,v),x),inp(UP,w))for u,v,w in T0]
   assert coeff(G,6,8,6)==targets[x],(j,z)
   G=[q for q in G if all(q)];H=canon(word(u,w)for u,v,w in G)
   assert len(H)==len(G)==14
   R[x].setdefault(H,(j,z,G))
 for x in xx:print(x,len(R[x]),flush=True)
 O=[]
 for x in xx:
  L0=list(R[x].items());rr.shuffle(L0);L0=L0[:240];D={};T0=targets[x]
  for (A0,x0),(B0,y0) in combinations(L0,2):
   C=canon(A0+B0);n=len(C)
   if n<=a.maxdim:D.setdefault(C,(x,x0,y0))
  counts[x]=len(D);Q=list(D.items());rr.shuffle(Q);Q.sort(key=lambda t:len(t[0]));
  # Half the budget on closest joins, half stratified across all distinct dimensions.
  F=collections.defaultdict(list)
  for c,v in Q:F[len(c)].append((c,v))
  for c,v in Q[:a.pairs//2]:
   if (c,v)in F[len(c)]:F[len(c)].remove((c,v));O.append(v)
  f0=a.pairs//2//max(1,len(F))
  for k,y in sorted(F.items()):O.extend(v for c,v in y[:max(1,f0)])
  print(x,len(D),dict(collections.Counter(map(len,D))),flush=True)
 fp=a.out.with_suffix('.txt')
 with fp.open('x')as f:
  print(len(O),file=f)
  for x,q,r in O:
   k=[(u,v,w)for u,v,w in q[2]]+[(u,0,w)for u,v,w in r[2]]
   print(x,len(k),file=f)
   for t in k:print(*t,file=f)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),banks={x:len(v)for x,v in R.items()},distinct_unions=counts,selected=[dict(E=x,local_seeds=[a[0],b[0]],raw_lines=[a[1],b[1]])for x,a,b in O],scope='Normalize actual output lines by standard matrix rank type, applying inverse transpose outer gauges to both private factors. Every projected bank exactly re-expands the same quotient. Pair spans combined without altering the target.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
