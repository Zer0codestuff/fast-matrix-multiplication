#!/usr/bin/env python3
"""Independent exhaust of all eight-subsets on an adversarial tiny fixture."""
from eight_short import *
def main():
 import random
 rng=random.Random(31049)
 M=[]
 for a in range(3):
  b=list(range(7));rng.shuffle(b)
  v=[1<<j for j in b]+[127]
  while len(v)<19:
   # Add repeated lines and nontrivial shorter circuits.
   v.append(v[len(v)-8] if len(v)%5==0 else rng.randrange(1,128))
  M.append(v)
 true=set();large=set()
 for I in C(range(19),8):
  f=[dep(m,I)for m in M]
  if ((f[0]&f[1])|(f[1]&f[2])|(f[2]&f[0]))!=255:continue
  true.add(I)
  if any(f[a]==255 and rank([m[i]for i in I])==7 for a,m in enumerate(M)):large.add(I)
 found=set()
 for a in range(3):
  inp=f"19 {a}\n"+"\n".join(" ".join(map(str,m))for m in M)
  r=subprocess.run([str(D/"eightjoin.run")],input=inp,text=True,capture_output=True,check=True)
  found.update(tuple(map(int,ln.split()))for ln in r.stdout.splitlines())
 assert found==large and large
 short=set(run(M));assert short|found==true
 print(json.dumps({"subsets":math.comb(19,8),"brute_closed":len(true),"full_circuit":len(large),"short_screen":len(short),"overlap":len(short&found),"match":True}))
if __name__=="__main__":main()
