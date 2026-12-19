#!/usr/bin/env python3
"""Symmetric planted witnesses of every second-quotient transversality shape."""
from three import *
def planted(x,y,H):
 r=len(H);k=len(H[0]);n=r-k
 D=tr(kernel(tr(H)));S=hcat(D,H);T=inv(S);assert T
 E=[mm(mm(T,diag(v)),S)for v in (x,y)]
 return [[row[:n]for row in M[:n]]for M in E]
def small():
 x=[0,1,2,0,0,1];y=[0,0,0,1,2,1]
 return planted(x,y,[[1]for _ in range(6)])
def shift(k):
 r=5*k+1;t=list(range(1,r+1));H=[[x**(2*j)for j in range(k)]for x in t]
 return planted([x**(2*k)for x in t],[x**(2*k+1)for x in t],H)
def block_diag(A,B):
 n=len(A);m=len(B)
 return [r+[0]*m for r in A]+[[0]*n+r for r in B]
def blockify(W):
 if not W:return small()
 F=W[0]
 for x in W[1:]:F=[block_diag(a,b)for a,b in zip(F,x)]
 return F
def main():
 cs=[]
 for k,s in [(1,0),(2,0),(2,1),(3,1),(3,2),(4,1),(4,2),(4,3),(5,4)]:
  F=blockify(([shift(s+1)]if s else[])+[small()]*(k-s-1 if s else k))
  n=len(F[0]);assert n==5*k-s
  f,g=models(*F);assert f[0]==k and len(f[3])==len(f[4])==k+s
  z=joint(*F,max(0,s));assert z["status"]=="commuting extension"
  assert z["size"]==n+k
  if s:
   # The two indicated forms already prove the dimension statement.
   V=I(k+s);ranks=[]
   for t in range(s+1):
    a=add(g[0],[[t*c for c in row]for row in g[1]])
    ranks.append(rank(a));V=inter(V,rows(a),k+s)
   assert ranks==[2*s]*(s+1) and len(V)==s
  else:ranks=[]
  cs.append({"n":n,"k":k,"s":s,"quotient_pair_space":k+s,"pencil_ranks":ranks,"row_intersection":s,"extension_size":z["size"]})
 print(json.dumps(cs,indent=2))
if __name__=="__main__":main()
