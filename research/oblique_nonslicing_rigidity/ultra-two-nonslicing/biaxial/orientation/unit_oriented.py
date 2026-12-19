"""Explicit integer 18-call unit-outer cover, plus independent tensor replay."""
from pathlib import Path
from itertools import product
from collections import defaultdict
import json,gzip,hashlib,sys
P=Path(__file__).parent

def make(m,n,B):
 assert all(1<=b<=n for b in B)and sum(B)==m*n
 call=[];rowowner={};pos=0
 for j,b in enumerate(B):
  cells=[divmod(t,n)for t in range(pos,pos+b)];pos+=b
  assert len({y for x,y in cells})==b
  rows=sorted({x for x,y in cells});assert len(rows)<=2 and (len(rows)==1 or rows[1]==rows[0]+1)
  call.append((rows,cells))
  for x,y in cells:assert (x,y)not in rowowner;rowowner[x,y]=j
 assert pos==m*n
 D=defaultdict(dict)
 for y in range(n):
  E={x:[t for t in call[rowowner[x,y]][0] if t!=x]for x in range(m)}
  # This is the true directed dependency; local labels are natural columns.
  assert all(len(s)<=1 and all(abs(x-v)==1 and x not in E[v]for v in s)for x,s in E.items())
  coeff={}
  def go(x):
   if x in coeff:return coeff[x]
   S={rowowner[x,y]:1}
   for t in E[x]:
    for i,v in go(t).items():S[i]=S.get(i,0)-v
   coeff[x]={i:v for i,v in S.items()if v};return coeff[x]
  for x in range(m):
   for i,z in go(x).items():D[i,y][y*m+x]=z
 T=defaultdict(int);rows=[];nonsandwich=[]
 for i,(V,M)in enumerate(call):
  dec_types=set()
  for j,y in M:
   Z=D[i,y];cols=[int(Z.get(y*m+x,0)%2) for x in range(m)];dec_types.add(tuple(cols))
   U={x:1 for x in V};W={y:1};rows.append((U,W,Z))
   for x,k in product(U,Z):T[x,y,k]+=Z[k]
  if len(dec_types-{(0,)*m})>1:nonsandwich.append(i)
 for i,j,z in product(range(m),range(n),range(m*n)):assert T[i,j,z]==int(z==j*m+i)
 return dict(shape=[m,1,n],call_shapes=[[1,1,b]for b in B],calls=len(call),tensor_checks=(m*n)**2,nonsandwich_calls_mod2=nonsandwich,ordered_row_supports=[x for x,y in call]),rows

def emit(J,T,p):
 def enc(d):return str(len(d))+' '+' '.join(str(v)for t in sorted(d.items())for v in t)
 raw=(f'FMMQ1 {" ".join(map(str,J["shape"]))} {len(T)}\n'+'\n'.join('1 1 '+' '.join(map(enc,z))for z in T)+'\n').encode('ascii')
 p.write_bytes(gzip.compress(raw,mtime=0));return hashlib.sha256(raw).hexdigest()
if __name__=='__main__':
 J,T=make(4,9,[2]*18);assert len(J['nonsandwich_calls_mod2'])>0
 if len(sys.argv)>1:J['uncompressed_sha256']=emit(J,T,Path(sys.argv[1]))
 print(json.dumps(J,indent=2))
