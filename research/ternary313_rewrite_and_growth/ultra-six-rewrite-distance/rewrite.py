#!/usr/bin/env python3
"""Exhaustive search for small compressible supports in an ordinary MM algorithm."""
import argparse, collections, hashlib,itertools,json,math,sys
from pathlib import Path
C=itertools.combinations
D=Path(__file__).resolve().parent
src=D.parent/"astra-A/FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json"
SHA="3d628b407fbbae4dc43d768b86972fe7025342fc3dbd6e45d110894dcaff4eef"
def bitset(v):return sum((a%2)<<i for i,a in enumerate(v))
def members(x):
 while x:
  v=x&-x;yield v.bit_length()-1;x^=v
def pivots(xs):
 p={}
 for x in xs:
  while x and x.bit_length() in p:x^=p[x.bit_length()]
  if x:p[x.bit_length()]=x
 return [k-1 for k in sorted(p)]
def rank(xs):return len(pivots(xs))
def embedded(xs):
 q=pivots(xs)
 return [sum((x>>k&1)<<j for j,k in enumerate(q)) for x in xs],len(q)
def circuits(M,K):
 # Parallel words are themselves two-circuits. Enumerate larger circuits
 # on distinct nonzero words, then expand individual labels.
 group=collections.defaultdict(list)
 for i,x in enumerate(M):group[x].append(i)
 assert 0 not in group
 gs=list(group)
 out=[(1<<a)|(1<<b) for G in group.values() for a,b in C(G,2)]
 pairs=collections.defaultdict(list)
 for a in range(len(gs)):
  for b in range(a+1,len(gs)):pairs[gs[a]^gs[b]].append((a,b))
 def add(z):
  if rank([gs[i] for i in z])!=len(z)-1:return
  out.extend(sum(1<<i for i in z1) for z1 in itertools.product(*(group[gs[t]] for t in z)))
 for c,g in enumerate(gs):
  for a,b in pairs.get(g,()):
   if b<c:add((a,b,c))
 if K>=4:
  for ls in pairs.values():
   for a,b in ls:
    for c,d in ls:
     if b<c:add((a,b,c,d))
 if K>=5:
  for c,d,e in C(range(len(gs)),3):
   for a,b in pairs.get(gs[c]^gs[d]^gs[e],()):
    if b<c:add((a,b,c,d,e))
 if K>=6:
  triples=collections.defaultdict(list)
  for c,d,e in C(range(len(gs)),3):triples[gs[c]^gs[d]^gs[e]].append((c,d,e))
  for ls in triples.values():
   for a,b,c in ls:
    for d,e,f in ls:
     if c<d:add((a,b,c,d,e,f))
 return out

def unionclosure(seed,K):
 # S need not be inclusion-minimal among *incidence-closed* sets.
 # For every vertex j in any closed S, the greedy extension from a
 # star through j produces some closed T_j inside S containing j.
 # S is thus the union of such completed searches. Join their answers.
 seed=list(set(seed));have=set(seed);work=list(seed)
 while work:
  s=work.pop()
  if s.bit_count()>=K:continue
  for t in seed:
   u=s|t
   if u.bit_count()<=K and u not in have:have.add(u);work.append(u)
 return have
def irreducibles(M,K):
 cards=[circuits(m,K) for m in M]
 print("circuits",[[sum(t.bit_count()==k for t in ss) for k in range(2,K+1)] for ss in cards],file=sys.stderr,flush=True)
 through=[[[] for _ in u] for u in M]
 for axis,ss in enumerate(cards):
  for s in ss:
   for j in members(s):through[axis][j].append(s)
 # Each term in a rank-deficient minimal support must lie in a binary
 # circuit in two axes. A rational dependence involving a chosen term need
 # not reduce to one involving that term; the exact-Q check below addresses this.
 stars=[]
 for j in range(len(M[0])):
  bucket=set()
  for a,b in C(range(3),2):
   for x in through[a][j]:
    for y in through[b][j]:
     z=x|y
     if z.bit_count()<=K:bucket.add(z)
  stars.append(sorted(bucket,key=int.bit_count))
 stack=list(set(x for ss in stars for x in ss))
 seen=set(stack);ok=[]
 while stack:
  s=stack.pop()
  for j in members(s):
   if any(x&s==x for x in stars[j]):continue
   for x in stars[j]:
    z=x|s
    if z.bit_count()<=K and z not in seen:seen.add(z);stack.append(z)
   break
  else:ok.append(s)
 print("star search",len(seen),"closed",len(ok),file=sys.stderr,flush=True)
 return sorted(unionclosure(ok,K))
def koszul(fs):
 for a in range(3):
  B,b=embedded(fs[(a+1)%3]); V,v=embedded(fs[(a+2)%3]);A,n=embedded(fs[a])
  for p in range(n):
   source=[sum(1<<i for i in I) for I in C(range(n),p)]
   targ={sum(1<<i for i in I):j for j,I in enumerate(C(range(n),p+1))}
   cap=math.comb(n-1,p)
   if min(len(source)*b,len(targ)*v)<=(len(A)-1)*cap:continue
   vec=[]
   for S in source:
    cols=[0]*b
    for ai,bi,ci in zip(A,B,V):
     y=0
     for i in members(ai & ~S):y^=ci<<(v*targ[S|1<<i])
     for j in members(bi):cols[j]^=y
    vec+=cols
   rk=rank(vec)
   if rk>(len(A)-1)*cap:return a,p,rk
 return None
def main():
 P=argparse.ArgumentParser();P.add_argument("K",nargs="?",type=int,default=5,choices=(4,5,6));args=P.parse_args();K=args.K
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 data=json.loads(raw); F=[[bitset(row) for row in data[k]] for k in "uvw"]
 ids=irreducibles(F,K)
 ans=collections.Counter();fail=[]
 for s in ids:
  S=list(members(s))
  z=koszul([[m[j] for j in S] for m in F])
  if z:ans[len(S)]+=1
  else:fail.append(S)
 print(json.dumps({"K":K,"closed":len(ids),"koszul":dict(ans),"unresolved":fail},separators=(",",":")))
if __name__=="__main__":main()
