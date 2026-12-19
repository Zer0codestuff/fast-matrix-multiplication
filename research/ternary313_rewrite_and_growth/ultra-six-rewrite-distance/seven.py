#!/usr/bin/env python3
from six import *
import functools,time
def dep(m,I):
 basis={};d=0
 for j,i in enumerate(I):
  x=m[i];y=1<<j
  while x and x.bit_length() in basis:
   z,w=basis[x.bit_length()];x^=z;y^=w
  if x:basis[x.bit_length()]=(x,y)
  else:d|=y
 return d
def covercheck(M,s):
 I=list(members(s));f=(1<<len(I))-1;a=dep(M[0],I);b=dep(M[1],I)
 if (a|b)!=f:return False
 c=dep(M[2],I);return ((a&b)|(b&c)|(a&c))==f
def fulls(M):
 G=collections.defaultdict(list)
 for i,x in enumerate(M):G[x].append(i)
 gs=list(G)
 for ln in helper("sevenjoin"," ".join(map(str,gs))):
  U=[G[gs[int(k)]] for k in ln.split()]
  for js in itertools.product(*U):yield sum(1<<j for j in js)
def starsmall(cs,K,whole):
 # Join circuits from two modes that overlap by at least max(1,k+l-K)
 # labels. Group by that number of labels; canonicalize the intersection
 # to avoid returning an overlapping pair more than once.
 count=collections.Counter();small=set()
 def sub(x,n):
  return (sum(1<<j for j in t) for t in C(members(x),n))
 for a,b in C(range(3),2):
  for k in range(2,K):
   x0=[x for x in cs[a] if x.bit_count()==k]
   for l in range(2,K):
    n=max(1,k+l-K);y0=[y for y in cs[b] if y.bit_count()==l]
    by=collections.defaultdict(list)
    for y in y0:
     for subm in sub(y,n):by[subm].append(y)
    for x in x0:
     for subm in sub(x,n):
      for y in by.get(subm,()):
       h=x&y
       if h!=subm and (h^subm)&((1<<(subm.bit_length()-1))-1):continue
       z=x|y
       if z.bit_count()==K:whole(z)
       else:small.add((z,h))
    count[k,l]+=1
 stars=[set() for i in range(313)]
 for z,h in small:
  for i in members(h):stars[i].add(z)
 return [sorted(g,key=int.bit_count)for g in stars]
def smallclosed(stars,K,check):
 stack=list(set(x for ss in stars for x in ss));seen=set(stack);ok=[]
 while stack:
  s=stack.pop()
  for j in members(s):
   if any(x&s==x for x in stars[j]):continue
   for x in stars[j]:
    z=x|s
    if z.bit_count()==K:check(z)
    elif z.bit_count()<K and z not in seen:seen.add(z);stack.append(z)
   break
  else:ok.append(s)
 return unionclosure(ok,K)
def trial(M,I):
 F=[embedded([A[i]for i in I])[0] for A in M];k=koszul(F)
 if k:return ("native",k)
 for axis,X in enumerate(F):
  d=max(X).bit_length()
  for u in range(1,1<<d):
   j=u.bit_length()-1;G=F.copy();G[axis]=[x^(u if x>>j&1 else 0)for x in X]
   k=koszul(G)
   if k:return ("projected",axis,u,k)
 return None
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);T=[d[k] for k in "uvw"];M=[[bitset(v) for v in A]for A in T]
 ca=[binarysix(m) for m in M];closed=set();ct=collections.Counter()
 # Limit the memo table size; repeated rejected masks only cost time.
 @functools.lru_cache(maxsize=131072)
 def check(s):
  if covercheck(M,s):closed.add(s)
 for i,m in enumerate(M):
  for t in fulls(m):ct[i]+=1;check(t)
  print("length7 circuits",i,ct[i],"closed",len(closed),flush=True,file=sys.stderr)
 st=starsmall(ca,7,check)
 print("short stars",sum(map(len,st)),"closed",len(closed),flush=True,file=sys.stderr)
 closed.update(smallclosed(st,7,check))
 ans=collections.Counter();fail=[]
 for s in sorted(closed):
  I=list(members(s));out=trial(M,I)
  if out:ans[len(I),out[0]]+=1
  else:fail.append(I)
 print(json.dumps({"circuits7":dict(ct),"closed":len(closed),"lower_bound":{str(k):v for k,v in ans.items()},"unresolved":fail},indent=2))
if __name__=="__main__":main()
