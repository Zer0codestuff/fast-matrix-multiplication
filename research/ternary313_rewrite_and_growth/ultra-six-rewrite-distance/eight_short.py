#!/usr/bin/env python3
from finite_finish import *
def feed(M):
 parts=[str(len(M[0]))]+[" ".join(map(str,m))for m in M]
 for m in M:
  g=binarysix(m)+list(fulls(m));parts.append(str(len(g)));parts.extend(str(x.bit_count())+" "+" ".join(map(str,members(x)))for x in g)
 return "\n".join(parts)
def run(M):
 r=subprocess.run([str(D/"narrow8.run")],input=feed(M),text=True,capture_output=True,check=True)
 print(r.stderr,flush=True,file=sys.stderr)
 got=set()
 for ln in r.stdout.splitlines():
  q=tuple(map(int,ln.split()));assert q[0]==8;I=q[1:];assert covercheck(M,sum(1<<j for j in I));got.add(I)
 return sorted(got)
def selftest(M):
 ids=[22,30,39,49,116,125,140,169,172,178,182,187,188,195,235,239,255,263,264,269]
 X=[[m[i] for i in ids] for m in M];pred=set(run(X))
 # Full-eight circuits are handled separately by the quartic join. The
 # short sieve is allowed to find some of them by incidental small stars.
 actual=set();other=set()
 for I in C(range(len(ids)),8):
  s=sum(1<<i for i in I)
  if covercheck(X,s):
   actual.add(I)
   if any(dep(m,I)==255 and rank([m[i]for i in I])==7 for m in X):other.add(I)
 assert pred<=actual and actual-other<=pred
 print("fixture",len(actual),len(other),len(pred),flush=True,file=sys.stderr)
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);M=[[bitset(v)for v in d[k]]for k in "uvw"];selftest(M)
 ok=collections.Counter();fail=[];st=run(M)
 for I in st:
  v=trial(M,I)
  if v:ok[v[0]]+=1
  else:fail.append(I)
 print(json.dumps({"scope":"closed eight-term supports without a required full eight-circuit; may overlap the large-circuit screen","closed":len(st),"koszul":dict(ok),"unresolved":fail},indent=2))
if __name__=="__main__":main()
