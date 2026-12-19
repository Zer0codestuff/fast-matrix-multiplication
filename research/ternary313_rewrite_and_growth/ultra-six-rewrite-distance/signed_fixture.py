#!/usr/bin/env python3
from rational7 import *
from finish import rr
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);ids=[22,30,39,49,116,125,128,140,169,172,178,182,187,188,195,235,239,250,255,263,264,269]
 # Overlap two fixtures to include binary-parallel but rational-independent
 # factors and the exceptional pair of complementary rational planes.
 subsets=[ids[:9]+ids[14:20],ids[3:9]+ids[13:]]
 result=[]
 for I in subsets:
  by=[]
  for k in "uvw":
   X=[d[k][i]for i in I];m=[bitset(v)for v in X];A=[vec(dict(enumerate(v)))for v in X]
   pred=local(A,7,binarysix(m)+list(fulls(m)));truth=set()
   for g in range(2,8):
    for J in C(range(len(I)),g):
     if rank([m[j]for j in J])==g:continue
     x=sum(1<<j for j in J)
     if any((w&x)==w for w in truth):continue
     if rr([X[j]for j in J])<g:truth.add(x)
   assert truth==pred
   by.append(len(truth))
  result.append({"labels":I,"circuits":by})
 print(json.dumps({"result":result,"matches":True}))
if __name__=="__main__":main()
