#!/usr/bin/env python3
from seven import *
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);M=[[bitset(v) for v in d[k]]for k in "uvw"]
 closed=set();stats=[]
 for a in range(3):
  inp=f"313 {a}\n"+"\n".join(" ".join(map(str,m))for m in M)
  r=subprocess.run([str(D/"eightjoin.run")],input=inp,text=True,capture_output=True,check=True)
  stats.append(r.stderr.strip());print(stats[-1],file=sys.stderr,flush=True)
  for ln in r.stdout.splitlines():
   I=tuple(map(int,ln.split()));assert covercheck(M,sum(1<<j for j in I));closed.add(I)
 ans=collections.Counter();fail=[]
 for I in sorted(closed):
  v=trial(M,I)
  if v:ans[v[0]]+=1
  else:fail.append(I)
 print(json.dumps({"scope":"eight-element supports containing a full binary eight-circuit in one or more modes","stats":stats,"candidates":len(closed),"koszul":dict(ans),"unresolved":fail},indent=2))
if __name__=="__main__":main()
