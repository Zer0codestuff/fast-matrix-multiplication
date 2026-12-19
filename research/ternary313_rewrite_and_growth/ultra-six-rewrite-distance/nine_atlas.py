#!/usr/bin/env python3
"""Constructive nine-term probe touching any incidence-closed eight-term support."""
from eight_short import *
from eight_finish import extend
from signed8_large import input8
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);T=[d[k]for k in "uvw"];M=[[bitset(v)for v in A]for A in T]
 G=set(run(M))
 for a in range(3):
  v=subprocess.run([str(D/"eightjoin.run")],input=input8(M,a),text=True,capture_output=True,check=True)
  G.update(tuple(map(int,s.split()))for s in v.stdout.splitlines())
 look=[]
 for m in M:
  v=collections.defaultdict(int)
  for j,w in enumerate(m):v[w]|=1<<j
  look.append(v)
 cand=set(); generated=0
 for I in G:
  masks=[]
  for m,L in zip(M,look):
   k=0
   for x in span([m[i]for i in I]):k|=L.get(x,0)
   masks.append(k)
  a,b,c=masks;h=((a&b)|(b&c)|(a&c))&~sum(1<<j for j in I)
  for j in members(h):
   cand.add(tuple(sorted((*I,j))));generated+=1
 print("eight-atlas",len(G),"compatible nine-supports",len(cand),"raw",generated,flush=True,file=sys.stderr)
 ans=collections.Counter();hard=[]
 for I in sorted(cand):
  z=trial(M,I)
  if z:ans[z[0]]+=1
  else:hard.append(I)
 print(json.dumps({"scope":"nine-sets extending an incidence-closed binary eight-set by a label in at least two of its factor spans","eight_sets":len(G),"compatible_nine_sets":len(cand),"exterior":dict(ans),"unresolved":hard},indent=2))
if __name__=="__main__":main()
