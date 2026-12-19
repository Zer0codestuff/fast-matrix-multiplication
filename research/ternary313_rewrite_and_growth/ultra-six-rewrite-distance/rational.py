"""Complete rational circuits through size five, using binary seeds + projected matroids."""
from rewrite import *
P=1009
def reduceby(v,B):
 for k,u in B:
  f=v[k]
  if f:v=bytes0((x-f*y)%P for x,y in zip(v,u))
 return v
bytes0=tuple
def norm(v):
 f=next((x for x in v if x),0)
 if not f:return None
 g=pow(f,-1,P)
 if f==1:return v
 return tuple(x*g%P for x in v)
def basis(M):
 B=[]
 for v in M:
  v=norm(reduceby(v,B))
  if v:B.append((next(i for i,x in enumerate(v) if x),v))
 return B
def comps(G,h):
 # Return all candidates of size h whose distinct projective quotient vectors
 # form a circuit. Every circuit containing an independent set C contracts
 # to a circuit after contracting precisely C.
 if h==1:
  yield from ((j,) for j in G.pop(None,[]));return
 G.pop(None,None)
 if h==2:
  for ids in G.values():yield from C(ids,2)
  return
 V=list(G)
 for i,u in enumerate(V):
  piv=next(k for k,x in enumerate(u) if x)
  H=collections.defaultdict(list)
  for j in range(i+1,len(V)):
   v=V[j]; h1=v[piv]
   q=norm(tuple((a-h1*b)%P for a,b in zip(v,u))) if h1 else v
   assert q is not None
   H[q].append(j)
  for ls in H.values():
   for a,b in C(ls,2):yield from itertools.product(G[u],G[V[a]],G[V[b]])
def truecircuits(A,K):
 assert K<=5
 M=[bitset(u) for u in A];A=[tuple(v%P for v in u) for u in A]
 ctl=set()
 for x in circuits(M,K):
  I=list(members(x));B=basis([A[i] for i in I])
  if len(B)<len(I):ctl.add(x);continue
  if len(I)==K:continue
  G=collections.defaultdict(list)
  for j,v in enumerate(A):
   if j not in I:G[norm(reduceby(v,B))].append(j)
  for h in range(1,K-len(I)+1):
   for J in comps(dict(G),h):
    S=I+list(J);z=sum(1<<j for j in S)
    if z in ctl:continue
    if all(len(basis([A[i] for i in S if i!=a]))==len(S)-1 for a in I):
     ctl.add(z)
 return sorted(ctl)
if __name__=="__main__":
 import rewrite
 raw=json.loads(src.read_bytes());T=[raw[k] for k in "uvw"];M=[[bitset(v) for v in A] for A in T]
 GG=[truecircuits(A,5) for A in T]
 print("rational circuits",[[sum(x.bit_count()==k for x in g) for k in range(2,6)]for g in GG],file=sys.stderr,flush=True)
 g=iter(GG);rewrite.circuits=lambda m,k:next(g)
 ids=irreducibles(M,5)
 ans=collections.Counter();fail=[]
 for s in ids:
  S=list(members(s))
  z=koszul([[m[j] for j in S] for m in M])
  if z:ans[len(S)]+=1
  else:fail.append(S)
 print(json.dumps({"K":5,"closed":len(ids),"koszul":dict(ans),"unresolved":fail},separators=(",",":")))
