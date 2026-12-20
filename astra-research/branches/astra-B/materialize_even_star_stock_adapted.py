"""Sparse paired-basis replay of the exact archived even source."""
from pathlib import Path
import gzip,sys,json,hashlib,time
from collections import defaultdict
from itertools import product
from fractions import Fraction as F
from math import gcd
from compile_E35_odd_steiner import construct
from install_E51_column_aggregate import load,read,write

def run(n,p):
 P,Q=construct.basis(n//2);P,Q=tuple([tuple((j,int(x))for j,x in enumerate(V)if x)for V in W]for W in (P,Q));t0=time.monotonic();name=f'{n}x{n}x{n}_Q_B-EVEN-STAR-stock-adapted';h=hashlib.sha256();M=[tuple((u*n+v,a*b)for (u,a),(v,b) in product(P[i],Q[j]))for i,j in product(range(n),repeat=2)]
 with gzip.open(p,'rt')as f:
    S,r=load(f);assert S==(n,n,n);name=f'{n}x{n}x{n}_m{r}_Q_B-EVEN-STAR-stock-adapted';cnt=0
    with gzip.GzipFile(filename=name+'.txt.gz',mode='wb',mtime=0,compresslevel=3)as z:
        class Sink:
            def write(self,q):h.update(q);z.write(q)
        O=Sink();O.write(f'FMMQ1 {n} {n} {n} {r}\n'.encode());
        for w,V in map(read,f):
            W=[]
            for T in V:
                R=defaultdict(int)
                for i,c in T:
                    for h0,a in M[i]:R[h0]+=a*c
                Y=sorted((i,v)for i,v in R.items()if v);g=gcd(*(v for i,v in Y));assert g;w*=g;W.append(tuple((i,v//g)for i,v in Y))
            write(O,w,W);cnt+=1
    assert cnt==r
 J=dict(shape=S,products=r,archive=name+'.txt.gz',parent=p,sha256_uncompressed=h.hexdigest(),scope='exact integer paired P,Q rebase (P^TQ=I)',seconds=time.monotonic()-t0);Path(name+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');print(J,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2])
