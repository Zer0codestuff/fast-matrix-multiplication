#!/usr/bin/env python3
from signed8_large import *
from signed_exterior import signed
import random
def narrow(T):
 M=[[bitset(v)for v in X]for X in T]
 parts=[str(len(M[0]))]+[" ".join(map(str,m))for m in M];cts=[]
 for a,(X,m) in enumerate(zip(T,M)):
  A=[vec(dict(enumerate(v)))for v in X];Q=local(A,7,binarysix(m)+list(fulls(m)))
  parts.append(str(len(Q)));parts.extend(str(x.bit_count())+" "+" ".join(map(str,members(x)))for x in Q);cts.append(len(Q))
 r=subprocess.run([str(D/"signednarrow.run")],input="\n".join(parts),text=True,capture_output=True,check=True)
 print(r.stderr,flush=True,file=sys.stderr)
 st=set()
 for ln in r.stdout.splitlines():
  q=tuple(map(int,ln.split()));assert q[0]==8;st.add(q[1:])
 return st,cts
def fixture():
 # Choose signed vectors with deliberate duplicates, three-circuits and
 # a difference between binary and signed projective dependence.
 rng=random.Random(631);T=[]
 for a in range(3):
  B=[[rng.choice((-1,0,1))for j in range(3)] for i in range(10)]
  X=[v if any(v)else[1,0,0]for v in B];X+=X[:3]+[[1,-1,1],[-1,-1,1]]
  T.append(X)
 st,_=narrow(T);actual=set()
 for I in C(range(15),8):
  # All factors have ambient dimension three; true 8-circuits do not occur.
  fs=[]
  for A in T:
   B=[tuple(x%P for x in A[i])for i in I];r=len(basis(B))
   fs.append(sum(1<<j for j in range(8)if len(basis(B[:j]+B[j+1:]))==r))
  if (fs[0]&fs[1])|(fs[0]&fs[2])|(fs[1]&fs[2])==255:actual.add(I)
 assert actual==st
 print("signed short fixture",len(actual),"of",math.comb(15,8),flush=True,file=sys.stderr)
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);T=[d[k]for k in "uvw"];M=[[bitset(v)for v in X]for X in T]
 fixture();st,ct=narrow(T);ok=collections.Counter();fail=[]
 for I in sorted(st):
  v=trial(M,I)
  if v:ok[v[0]]+=1
  else:fail.append(I)
 good={};rem=[]
 for I in fail:
  z=signed(T,I)
  if z:good[str(I)]=z
  else:rem.append(I)
 print(json.dumps({"scope":"signed supports of eight covered by short circuits","signed_circuits_through7":ct,"supports":len(st),"binary_minors":dict(ok),"signed_minors":good,"unresolved":rem},indent=2))
if __name__=="__main__":main()
