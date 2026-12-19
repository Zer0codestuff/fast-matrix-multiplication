#!/usr/bin/env python3
"""Exhaustive matrix-slice completion for seven-term binary exceptions."""
from seven import *
def span(X):
 F={0}
 for x in X:F|={y^x for y in F}
 return F
def complete(M,I):
 F=[embedded([A[i]for i in I]) for A in M];a=max(range(3),key=lambda j:F[j][1]);(x,n),(y,b),(z,c)=F[a],F[(a+1)%3],F[(a+2)%3]
 def outer(v,w):return sum(w<<(i*c)for i in members(v))
 slices=[0]*n
 for xx,yy,zz in zip(x,y,z):
  for i in members(xx):slices[i]^=outer(yy,zz)
 U=span(slices);K={outer(i,j)for i in range(1,1<<b)for j in range(1,1<<c)};D=collections.Counter()
 assert len(U)==1<<n and n in (5,6)
 for e in ({0}|K if n<6 else [0]):
  V=U|{u^e for u in U};y0=V&K;R=span(y0);D[rank(y0)]+=1
  assert not U<=R
 return {"axis":a,"slicedim":n,"matrix_shape":[b,c],"extensions_by_rank_of_rank_one_span":dict(D)}
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);M=[[bitset(v)for v in d[k]]for k in "uvw"]
 b=json.loads((D/"seven-binary.json").read_text())
 final={str(I):complete(M,I) for I in b["unresolved"]}
 assert b["closed"]==sum(b["lower_bound"].values())+len(final)
 print(json.dumps({"subsets_of_size7":math.comb(313,7),"nonempty_subsets_through7":sum(math.comb(313,k)for k in range(1,8)),"remaining_cases":final,"unresolved":[]},indent=2))
if __name__=="__main__":main()
