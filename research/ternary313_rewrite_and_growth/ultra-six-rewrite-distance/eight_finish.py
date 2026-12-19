#!/usr/bin/env python3
"""Exact bounded extension of a binary slice space by rank-one dyads."""
from finite_finish import *
def eliminate(X):
 B={}
 for v in X:
  while v and v.bit_length() in B:v^=B[v.bit_length()]
  if v:B[v.bit_length()]=v
 return B
def remainder(x,B):
 for j in sorted(B,reverse=True):
  if x>>(j-1)&1:x^=B[j]
 return x
def extend(M,I,r):
 fs=[embedded([A[i]for i in I]) for A in M];a=max(range(3),key=lambda j:fs[j][1]);(x,n),(y,b),(z,c)=fs[a],fs[(a+1)%3],fs[(a+2)%3]
 def outer(v,w):return sum(w<<(i*c)for i in members(v))
 slices=[0]*n
 for xx,yy,zz in zip(x,y,z):
  for i in members(xx):slices[i]^=outer(yy,zz)
 bas=eliminate(slices);d=len(bas);assert n==d
 G=collections.defaultdict(list);fac={}
 for i in range(1,1<<b):
  for j in range(1,1<<c):
   v=outer(i,j);G[remainder(v,bas)].append(v);fac[v]=(i,j)
 Z=list(sorted(set(G)-{0})); vis=collections.Counter();best={}
 for t in range(r-d+1):
  top=0
  for P in C(Z,t):
   L=[0]
   for g in P:
    if g in L:break
    L.extend([x^g for x in L])
   if len(L)!=(1<<t):continue
   vis[t]+=1
   # Only rank-one matrices whose coset belongs to L can appear.
   N=sum(len(G.get(j,()))for j in L);top=max(top,N)
   if N<d+t:continue
   X=[v for j in L for v in G.get(j,())];B=eliminate(X)
   if len(B)==d+t:
    # Find specific atom basis, then solve the flattening equations.
    basisatoms=[];piv={}
    for v in X:
     h=v;code=1<<len(basisatoms)
     while h and h.bit_length() in piv:
      k,idx=piv[h.bit_length()];h^=k;code^=idx
     if h:piv[h.bit_length()]=(h,code);basisatoms.append(v)
    solu=[0]*len(basisatoms)
    for i,sl in enumerate(slices):
     h=sl;code=0
     while h:
      k,idx=piv[h.bit_length()];h^=k;code^=idx
     for j in members(code):solu[j]|=1<<i
    result=[]
    for j,w in enumerate(basisatoms):
     t0=[0,0,0];t0[a]=solu[j];t0[(a+1)%3],t0[(a+2)%3]=fac[w];result.append(t0)
    return {"a":a,"d":d,"b":b,"c":c,"basis":result}
  best[t]=top
 return {"axis":a,"slicedim":d,"matrix_shape":[b,c],"extensions":dict(vis),"max_atoms":best,"unresolved":False}
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);M=[[bitset(v)for v in d[k]]for k in "uvw"]
 cs=json.loads((D/"eight-short.json").read_text())["unresolved"]
 cs+=json.loads((D/"eight-large-circuit.json").read_text())["unresolved"]
 R={};win=[]
 for I in sorted(set(map(tuple,cs))):
  v=extend(M,I,7);R[str(I)]=v
  if "basis" in v:win.append(I)
 print(json.dumps({"subsets_of_size_eight":math.comb(313,8),"nonempty_subsets_through_eight":sum(math.comb(313,k)for k in range(1,9)),"exceptional":R,"compressions":win},indent=2))
if __name__=="__main__":main()
