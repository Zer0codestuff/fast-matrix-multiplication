#!/usr/bin/env python3
"""Independent small signed full-circuit census and concision checks."""
from signed8_large import *
from finish import rr
from signed_exterior import compress
def fixture():
 import random
 rng=random.Random(631)
 X=[[1,1,0,0,0,0,0],[1,-1,0,0,0,0,0]]+[[int(j in (i,i+1))for j in range(7)]for i in range(1,6)]+[[0,0,0,0,0,0,1]]
 T=[]
 for a in range(3):
  b=list(range(8));rng.shuffle(b)
  t=[X[i]for i in b]+[[rng.randrange(-1,2)for j in range(7)]for _ in range(4)]
  T.append(t)
 M=[[bitset(v)for v in A]for A in T];Xt=[[vec(dict(enumerate(v)))for v in A]for A in T];truth=[set()for _ in T]
 for S in C(range(12),8):
  sr=[];masks=[];word=sum(1<<j for j in S)
  for A in T:
   r=rr([A[i]for i in S]);sr.append(r)
   mask=sum(1<<j for j,i in enumerate(S) if rr([A[k]for k in S if k!=i])==r);masks.append(mask)
  if (masks[0]&masks[1])|(masks[0]&masks[2])|(masks[1]&masks[2])!=255:continue
  for a in range(3):
   if sr[a]==7 and masks[a]==255:truth[a].add(word)
 for a in range(3):
  g=run(M,Xt,a);assert g==truth[a] and 255 in g
 return [len(x)for x in truth]
def concision(T,I,a):
 fs=[]
 for t in range(3):
  X=T[(a+t)%3];J=compress([X[i]for i in I])[1];fs.append([[X[i][j]for j in J]for i in I])
 A,B,C1=fs;n=len(A[0])
 mats=[[sum(a[h]*b[i]*c[j]for a,b,c in zip(A,B,C1))for i in range(len(B[0]))for j in range(len(C1[0]))]for h in range(n)]
 assert rr(mats)==n==6
 return n
def main():
 import ast
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);T=[d[k]for k in "uvw"]
 cs=json.loads((D/"eight-signed-incidence.json").read_text())["certificates"]
 result={s:concision(T,ast.literal_eval(s),z["axis"])for s,z in cs.items()}
 print(json.dumps({"signed_fixture_full_circuits_by_axis":fixture(),"fixture_subsets":math.comb(12,8),"source_native_slice_dimensions":result},indent=2))
if __name__=="__main__":main()
