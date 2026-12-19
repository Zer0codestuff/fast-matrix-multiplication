#!/usr/bin/env python3
"""Signed seven-label circuit census on the supplied 313-term algorithm."""
from seven import *
def vec(v):
 x=tuple(sorted((i,y)for i,y in v.items() if y))
 if not x:return ()
 g=math.gcd(*(a for i,a in x));g*=1 if x[0][1]>0 else -1
 return tuple((i,a//g)for i,a in x)
def reduct(v,B):
 for k,u,a in B:
  f=next((x for j,x in v if j==k),0)
  if f:
   z={i:w*a for i,w in v}
   for j,w in u:z[j]=z.get(j,0)-f*w
   v=vec(z)
   if not v:return ()
 return v
def echelon(A):
 B=[]
 for u in A:
  v=reduct(u,B)
  if v:B.append((v[0][0],v,v[0][1]))
 return B
def modword(v):return sum(1<<j for j,x in v if x%2)
def binarysmall(M,K):
 if K>=4:return circuits(M,K)
 G=collections.defaultdict(list)
 for i,w in enumerate(M):G[w].append(i)
 gs=list(G); ix={x:i for i,x in enumerate(gs)}
 out=[(1<<a)|(1<<b)for v in G.values()for a,b in C(v,2)]
 if K==3:
  for a,x in enumerate(gs):
   for j in range(a+1,len(gs)):
    y=gs[j];k=ix.get(x^y,-1)
    if k>j:out.extend((1<<u)|(1<<v)|(1<<w)for u in G[x] for v in G[y]for w in G[gs[k]])
 return out
def local(A,K,pre=None):
 # A contains nonzero primitive integral projective representatives and
 # may contain parallel labels. Its sparse integer coordinates admit
 # direct characteristic-zero row reduction. No prime assumption is needed.
 if K<2:return set()
 if K==2:
  g=collections.defaultdict(list)
  for i,v in enumerate(A):g[v].append(i)
  return {(1<<a)|(1<<b)for v in g.values()for a,b in C(v,2)}
 if pre is None:pre=binarysmall([modword(v)for v in A],K)
 ctl=set();sup=[sum(1<<j for j,_ in v)for v in A]
 for x in pre:
  I=list(members(x));B=echelon(A[i] for i in I)
  if len(B)<len(I):ctl.add(x);continue
  t=K-len(I)
  if not t:continue
  mask=0
  for i in I:mask|=sup[i]
  # A projected zero supplies one extra label; outside the union of
  # support of the seed no cancellation into its span is possible.
  if t==1:
   J=[j for j,v in enumerate(A) if not (x>>j&1) and sup[j]&~mask==0 and not reduct(v,B)]
   extras=[(j,)for j in J]
  else:
   G=collections.defaultdict(list)
   for j,v in enumerate(A):
    if not (x>>j&1):G[reduct(v,B)].append(j)
   extras=[(j,)for j in G.pop((),())]
   extras.extend(U for z in G.values()for U in C(z,2))
   if t>=3:
    vs=list(G)
    # Distinct projective words have no rational two-circuits, so the
    # recursive search runs only on distinct quotient lines. Expand back.
    for y in local(vs,t):
     extras.extend(itertools.product(*(G[vs[k]]for k in members(y))))
  for J in extras:
   z=x|sum(1<<j for j in J)
   if z in ctl:continue
   S=I+list(J)
   # Since J is a circuit in the contraction, its proper subsets all
   # give full rank with the seed. Only deletions inside the seed remain.
   if all(len(echelon(A[i] for i in S if i!=a))==len(S)-1 for a in I):ctl.add(z)
 return ctl
def collect(cq):
 # Compute the two-mode incidence mask from the exact list of all signed
 # circuits; a circuit contained in S certifies every label that it uses.
 small=[set(t for t in s if t.bit_count()<7)for s in cq];big=[s-sm for s,sm in zip(cq,small)]
 def check(s):
  fs=[s if s in b else 0 for b in big]
  t=s
  while t:
   if t.bit_count()>=2:
    for a in range(3):
     if fs[a]!=s and t in small[a]:fs[a]|=t
   t=(t-1)&s
  if (fs[0]&fs[1])|(fs[0]&fs[2])|(fs[1]&fs[2])==s:
   closed.add(s)
 closed=set()
 @functools.lru_cache(maxsize=131072)
 def test(s):check(s)
 for b in big:
  for s in b:test(s)
 stars=starsmall(small,7,test)
 closed.update(smallclosed(stars,7,test))
 return closed
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);T=[d[k]for k in "uvw"];M=[[bitset(v)for v in A]for A in T];cq=[]
 for i,(X,m) in enumerate(zip(T,M)):
  B=binarysix(m)+list(fulls(m));A=[vec(dict(enumerate(v)))for v in X];Q=local(A,7,B);cq.append(Q)
  print("signed seven",i,len(B),len(Q),flush=True,file=sys.stderr)
 st=collect(cq);ans=collections.Counter();fail=[]
 for s in sorted(st):
  I=list(members(s));v=trial(M,I)
  if v:ans[len(I),v[0]]+=1
  else:fail.append(I)
 print(json.dumps({"circuits":[[sum(x.bit_count()==k for x in s)for k in range(2,8)]for s in cq],"closed":len(st),"koszul":{str(k):v for k,v in ans.items()},"unresolved":fail},indent=2))
if __name__=="__main__":main()
