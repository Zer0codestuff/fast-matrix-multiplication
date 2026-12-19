"""Equal erased row sectors, k data symbols plus one parity. Ordinary rings, no division in coding."""
from emit_three import orient
from pathlib import Path
import gzip,sys,hashlib

def run(src,dst,h,s,r,k):
 m=(k+1)*h;x=k*h;want=(x,s,r);out=(m,s,k*r);H=hashlib.sha256();T=[]
 with gzip.open(src,'rt')as f:
  hdr=f.readline().split();old=tuple(map(int,hdr[1:4]));rank=int(hdr[4]);assert hdr[0]=='FMMQ1'
  for l in f:
   it=iter(map(int,l.split()));n=next(it);d=next(it);vs=[{next(it):next(it) for _ in range(next(it))}for _ in range(3)];assert next(it,None) is None;T.append((n,d,*orient(old,want,vs)))
 assert len(T)==rank
 def enc(v):z=sorted(v.items());assert z and all(c for _,c in z);return ' '.join(map(str,[len(z),*(a for ic in z for a in ic)]))
 def wr(g,l):bb=(l+'\n').encode();g.write(bb);H.update(bb)
 with dst.open('wb')as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0) as f:
  wr(f,'FMMQ1 %d %d %d %d'%(*out,(k+1)*rank))
  for c in range(k+1):
   def row(i):return i+(h if i>=c*h else 0)
   for n,d,u,v,w in T:
    U={row(i//s)*s+i%s:val for i,val in u.items()};V={};W={}
    for i,val in v.items():
     j,b=divmod(i,r)
     for part in (range(k) if c==k else (c,)):V[j*k*r+part*r+b]=val
    for i,val in w.items():
     b,j=divmod(i,x);I=row(j);g=I//h;assert g!=c
     relevant=((g,1),) if c==k else ((c,1),) if g==k else ((c,1),(g,-1))
     for part,sg in relevant:W[(part*r+b)*m+I]=val*sg
    wr(f,f'{n} {d} {enc(U)} {enc(V)} {enc(W)}')
 return out,(k+1)*rank,H.hexdigest()
if __name__=='__main__':print(*run(Path(sys.argv[1]),Path(sys.argv[2]),*map(int,sys.argv[3:])))
