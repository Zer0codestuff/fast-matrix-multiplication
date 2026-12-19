#!/usr/bin/env python3
from finite_finish import *
def use(M,I,r=8):
 fs=[embedded([A[i]for i in I]) for A in M];a=max(range(3),key=lambda j:fs[j][1]);(x,n),(y,b),(z,c)=fs[a],fs[(a+1)%3],fs[(a+2)%3]
 slices=[0]*n
 for xx,yy,zz in zip(x,y,z):
  w=sum(zz<<(j*c)for j in members(yy))
  for j in members(xx):slices[j]^=w
 assert rank(slices)==n
 inp=f"{n} {b} {c} {r}\n"+" ".join(map(str,slices))
 out=subprocess.run([str(D/"packet2.run")],input=inp,text=True,capture_output=True,check=True)
 return {"axis":a,"slicedim":n,"matrix_shape":[b,c],"result":out.stdout.strip()}
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);M=[[bitset(v)for v in d[k]]for k in "uvw"]
 st=json.loads((D/"nine-atlas.json").read_text())["unresolved"];g={};win=[]
 for I in st:
  z=use(M,I);g[str(I)]=z
  if z["result"].startswith("WIN"):win.append(I)
 print(json.dumps({"scope":"nine-slot neighbors only","candidates":len(st),"cases":g,"compressions":win},indent=2))
if __name__=="__main__":main()
