"""Independently replay projection-aware integral survivor tapes, exact only."""
from pathlib import Path
import json,itertools as it,hashlib
from flint import fmpq as Q
from fmm_a1984_KauersWood_667_restriction import reduced,compress,verify
def read(p):
 raw=list(map(int,p.read_text().split()));m,n,p0,k=raw[:4];assert (m,n,p0)==(6,6,7)
 D=raw[4:];size=[36,42,42];assert len(D)==k*sum(size)
 F=[[D[sum(size[:h])*k+r*size[h]:sum(size[:h])*k+(r+1)*size[h]] for h in range(3)]for r in range(k)]
 for f in F:f[2]=[f[2][6*j+i]for i in range(6)for j in range(7)]
 assert verify(F,(6,6,7))==0
 return F
def main():
 P=sorted(Path('.').glob('FMM-A1990-KW-proj-aware-*.txt'),key=lambda p:int(p.stem.split('-')[-1]))
 assert P
 R=[];best=999
 for p in P:
  F=read(p);u=list(map(Q,[1,0,0,0,0,0,0]));v=list(map(Q,[1,0,0,1,1,0,0]))
  G=reduced(F,u,v);raw=len(G);test=verify(G,(6,6,6));assert not test
  while True:
   W=[compress(G,h)for h in range(3)];T=min(W,key=len)
   if len(T)>=len(G):break
   G=T
  assert verify(G,(6,6,6))==0
  h=hashlib.sha256(p.read_bytes()).hexdigest()
  if len(G)<=best:
   best=len(G);print('exact',p.name,len(F),raw,best,h,flush=True)
   W={'rank':best,'parent':p.name,'sha256':h,'checked':6**6,'all_integer':all(z.denominator==1 for t in G for w in t for z in w),
      'formula':[[[str(z)for z in w]for w in t]for t in G]}
   with Path(f'FMM-A1991-KW-verified-{p.stem.split("-")[-1]}-r{best}.json').open('x')as file:json.dump(W,file,indent=2)
  R.append(dict(name=p.name,sha=h,rectangular=len(F),raw=raw,verified=len(G)))
 with Path('FMM-A1991-KW-projection-aware-results.json').open('x')as file:json.dump(dict(best=best,results=R),file,indent=2)
if __name__=='__main__':main()
