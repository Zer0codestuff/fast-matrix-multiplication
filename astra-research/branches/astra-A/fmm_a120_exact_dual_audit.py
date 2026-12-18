"""Audit A117 duals by direct contraction, independent of packed elimination."""
from fmm_a72_principal_block_slice import *
from math import prod
def main():
  import sys
  src,pr,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());R=[]
  for X in P['results']:
    cp=X['proof']
    if cp is None:continue
    ids=X['ids'];Y,A=mk_compact(T,ids);ds=list(map(len,Y));n=prod(ds)
    assert ds==X['shape'];D=[0]*n
    for i,w in cp['dual']:D[i]=w
    F0=[[[D[(i*ds[1]+j)*ds[2]+k] for k in range(ds[2])] for j in range(ds[1])] for i in range(ds[0])]
    coeffs=[]
    for i in ids:
       c=[coord(Y[k],primitive(T[i][k])[0]) for k in range(3)]
       coeffs.append(c)
    for k in range(3):
       U=rot(F0,k)
       for c in coeffs:
          a,b=c[(k+1)%3],c[(k+2)%3]
          for M in U:
             v=sum(x*y*M[i][j] for i,x in enumerate(a) for j,y in enumerate(b))
             assert v.denominator==1 and v.numerator%3==0
    q=sum(int(v)*w for v,w in zip(D,sum([sum(r,[]) for r in A],[])))%3
    assert q==cp['pairing'] and q
    R.append(dict(slot_count=len(ids),dual_support=len(cp['dual']),column_checks=len(ids)*sum(ds),pairing=q))
  with out.open('x') as q:json.dump(dict(format=sh,checks=R),q,indent=2);q.write('\n')
  print(R,flush=True)
if __name__=='__main__':main()
