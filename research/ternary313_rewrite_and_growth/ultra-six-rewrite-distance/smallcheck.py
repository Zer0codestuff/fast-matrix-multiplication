#!/usr/bin/env python3
"""Compare the circuit-join implementation with all subsets on a 20-term fixture."""
from seven import *
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);ids=[22,30,39,49,116,125,140,169,172,178,182,187,188,195,235,239,255,263,264,269]
 M=[[bitset(d[k][i]) for i in ids] for k in "uvw"]
 truth=set();chosen=[[],[],[]]
 for size in range(2,8):
  for g in C(range(len(ids)),size):
   mask=sum(1<<i for i in g);full=(1<<size)-1;hs=[dep(m,g)for m in M]
   if ((hs[0]&hs[1])|(hs[1]&hs[2])|(hs[0]&hs[2]))==full:truth.add(mask)
   for a in range(3):
    if hs[a]==full and rank([M[a][j] for j in g])==size-1:chosen[a].append(mask)
 ca=[binarysix(m) for m in M]
 closed=set()
 def check(s):
  if covercheck(M,s):closed.add(s)
 for i,m in enumerate(M):
  f=set(fulls(m));assert (set(ca[i])|f)==set(chosen[i])
  for s in f:check(s)
 closed.update(smallclosed(starsmall(ca,7,check),7,check))
 assert closed==truth
 print(json.dumps({"fixture":ids,"subsets_checked":sum(math.comb(len(ids),k)for k in range(2,8)),"closed":len(closed),"exact_match":True}))
if __name__=="__main__":main()
