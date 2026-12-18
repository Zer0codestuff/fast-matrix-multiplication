"""Generate and independently validate A95's finite-field seed and best witness."""
from fmm_a83_atom_integral_beam import *
import numpy as np
def main():
  import sys
  src,pr,sx,ox=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(y['ids'] for y in P['atoms'] if y['old_count']==11)
  U,A=mk_compact(T,ids);ds=list(map(len,U))
  if not sx.exists():
     _,Pa=data(ox)
     V=[tuple(coord(U[k],t[k]) for k in range(3)) for t in Pa]
     assert all(x.denominator==1 for t in V for u in t for x in u)
     Z=[]
     for t in V:
        zz=[]
        for u in t:
          zz.extend(sum(1<<j for j,x in enumerate(u) if x%3==k) for k in (1,2))
        Z.append(zz)
     with sx.open('x') as q:
        q.write(' '.join(map(str,[*ds,len(Z)]))+'\n')
        for u in Z:q.write(' '.join(map(str,u))+'\n')
  l=sx.read_text().splitlines();header=list(map(int,l[0].split()));assert header[:3]==ds and header[3]==len(l)-1
  B=[]
  for t in l[1:]:
     V=list(map(int,t.split()));Q=[]
     for j in range(3):
       m,n=V[2*j:2*j+2];assert not m&n and (m|n)<1<<ds[j]
       Q.append(tuple(((m>>i)&1)+2*((n>>i)&1) for i in range(ds[j])))
     B.append(Tm(tuple(Q),1))
  D=np.asarray(exact(B,ds),dtype=np.int64)%3
  assert np.all(D==np.asarray(A,dtype=np.int64)%3)
  print('verified independently: mod3, atom11, dimensions',ds,'rank bound',len(B))
if __name__=='__main__':main()
