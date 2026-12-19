"""Three ordinary matrix-product calls with row-by-row [3,2] parity decoding.
Input/output: sparse FMMQ1 trace factors, plain Python standard library.
"""
from pathlib import Path
from itertools import permutations
import sys,gzip,hashlib

def orient(old,new,vs):
 perm=next(p for p in permutations(range(3)) if tuple(old[i] for i in p)==new);F=[]
 for d in range(3):
  a,b=perm[d],perm[(d+1)%3]
  if b==(a+1)%3:F.append(vs[a]);continue
  F.append({(j%old[a])*old[b]+j//old[a]:v for j,v in vs[b].items()})
 return F

def emit(src,dst,x,s,r):
 assert x%2==0;t=x//2;M=3*t;new=(x,s,r);out=(M,s,r*2);H=hashlib.sha256();inputs=[]
 with gzip.open(src,'rt') as f:
  hdr=f.readline().split();assert hdr[0]=='FMMQ1';old=tuple(map(int,hdr[1:4]));rank=int(hdr[4]);
  for l in f:
   it=iter(map(int,l.split()));n=next(it);d=next(it);cols=[{next(it):next(it) for _ in range(next(it))} for _ in range(3)];assert next(it,None) is None
   inputs.append((n,d,*orient(old,new,cols)))
 assert rank==len(inputs)
 def enc(v):
  z=sorted((i,w) for i,w in v.items() if w);assert z;return ' '.join(map(str,[len(z),*(q for p in z for q in p)]))
 def wr(g,text):bb=(text+'\n').encode();H.update(bb);g.write(bb)
 with dst.open('wb') as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0,compresslevel=6) as g:
  wr(g,'FMMQ1 %d %d %d %d'%(*out,3*rank))
  for call,groups in enumerate(((0,1),(0,2),(1,2))):
   def row(i):return groups[i//t]*t+i%t
   for n,d,u,v,w in inputs:
    U={row(i//s)*s+i%s:c for i,c in u.items()};V={};W={}
    for i,c in v.items():
     j,k=divmod(i,r)
     for part in ((0,) if call==0 else (1,) if call==1 else (0,1)):V[j*2*r+part*r+k]=c
    for i,c in w.items():
     k,l=divmod(i,x);I=row(l);group=I//t
     # Row sectors 0,1,2 see calls 01, 02, 12. Decode the two output blocks.
     dec={ (0,0):[(0,1)], (1,0):[(1,1)], (0,1):[(0,1),(1,-1)], (2,1):[(1,1)], (1,2):[(0,-1),(1,1)], (2,2):[(0,1)] }[call,group]
     for part,sg in dec:W[(part*r+k)*M+I]=sg*c
    wr(g,f'{n} {d} {enc(U)} {enc(V)} {enc(W)}')
 return out,3*rank,H.hexdigest()
if __name__=='__main__':print(*emit(Path(sys.argv[1]),Path(sys.argv[2]),*map(int,sys.argv[3:])))
