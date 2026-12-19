#!/usr/bin/env python3
from rational import *
import subprocess
import rewrite
def helper(name, inp):
 # Avoid an unbounded write/read pipeline; output consists of distinct
 # projective joins and is smaller than the in-memory input data.
 return subprocess.run([str(D/(name+".run"))],input=inp,text=True,capture_output=True,check=True).stdout.splitlines()
def binarysix(M):
 G=collections.defaultdict(list)
 for i,x in enumerate(M):G[x].append(i)
 gs=list(G)
 simple=helper("join"," ".join(map(str,gs)))
 out=circuits(M,5)
 for ln in simple:
  U=[G[gs[int(k)]] for k in ln.split()]
  out.extend(sum(1<<j for j in js) for js in itertools.product(*U))
 return out
def rationalized(A,cs):
 A=[tuple(v%P for v in u) for u in A]
 ctl=set()
 for x in cs:
  I=list(members(x));B=basis([A[i] for i in I])
  if len(B)<len(I):ctl.add(x);continue
  if len(I)==6:continue
  G=collections.defaultdict(list)
  for j,v in enumerate(A):
   if j not in I:G[norm(reduceby(v,B))].append(j)
  for h in range(1,min(3,6-len(I))+1):
   for J in comps(dict(G),h):
    S=I+list(J);z=sum(1<<j for j in S)
    if z in ctl:continue
    if all(len(basis([A[i] for i in S if i!=a]))==len(S)-1 for a in I):
     ctl.add(z)
  if len(I)==2:
   G.pop(None,None);V=list(G)
   lines=helper("quads",str(len(V))+" "+str(len(V[0]))+"\n"+"\n".join(" ".join(map(str,v)) for v in V))
   for ln in lines:
    U=[G[V[int(k)]] for k in ln.split()]
    for J in itertools.product(*U):
     S=I+list(J);z=sum(1<<j for j in S)
     if z not in ctl and len(basis([A[j] for j in S]))==5 and all(len(basis([A[i] for i in S if i!=a]))==5 for a in S):
      ctl.add(z)
 return sorted(ctl)
def find(cs,M):
 it=iter(cs);rewrite.circuits=lambda m,k:next(it)
 # If S contains a full-size circuit in any axis, S is exactly that
 # circuit. Test its other slots directly; this drastically shrinks joins.
 big=set(t for ls in cs for t in ls if t.bit_count()==6)
 small=[[t for t in ls if t.bit_count()<6] for ls in cs]
 def ind(ls):
  d=collections.defaultdict(set)
  for t in ls:
   for j in members(t):d[j].add(t)
  return d
 smallind=[ind(ls) for ls in small]; bigaxis=[set(t for t in ls if t.bit_count()==6) for ls in cs]
 closed=set()
 for t in big:
  count=[0]*3
  for i in range(3):
   if t in bigaxis[i]:count[i]=t;continue
   for j in members(t):
    if any(u&t==u for u in smallind[i][j]):count[i]|=1<<j
  a,b,c=count
  if ((a&b)|(b&c)|(a&c))==t:closed.add(t)
 it=iter(small);rewrite.circuits=lambda m,k:next(it)
 closed.update(irreducibles(M,6))
 return sorted(closed)
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);T=[d[k] for k in "uvw"];M=[[bitset(v) for v in A] for A in T]
 cb=[];cq=[]
 for i,(A,m) in enumerate(zip(T,M)):
  v=binarysix(m);cb.append(v)
  print("axis",i,"binary",len(v),flush=True,file=sys.stderr)
  q=rationalized(A,v);cq.append(q)
  print("axis",i,"rational",len(q),flush=True,file=sys.stderr)
 result={}
 for label,cs in [("binary",cb),("rational",cq)]:
  st=find(cs,M); fail=[];ans=collections.Counter()
  for s in st:
   S=list(members(s))
   k=koszul([[m[j] for j in S] for m in M])
   if not k:fail.append(S)
   else:ans[len(S)]+=1
  result[label]={"circuits":[[sum(s.bit_count()==k for s in ls) for k in range(2,7)] for ls in cs],"sets":len(st),"koszul":dict(ans),"unresolved":fail}
 print(json.dumps(result,indent=2))
if __name__=="__main__":main()
