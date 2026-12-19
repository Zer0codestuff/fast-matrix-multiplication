"""Write exact F2 seed triples from the pinned Kauers archive."""
import argparse,tarfile,hashlib
from pathlib import Path
from fmm_dyadic_kauers_tangent import parse,tran
from fmm_dyadic_catalog_tangent import verify

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--step',type=int,default=5);a=P.parse_args()
    X=Path('C91-kauers-333x23.tgz')
    assert hashlib.sha256(X.read_bytes()).hexdigest()=='bfe79080120ab9eb55e04126d943df7b2c279544bf13ba623488a1f527ca1923'
    c=0;seeds=[]
    with tarfile.open(X,mode='r|gz') as h:
        for m in h:
            if not (m.isfile() and m.name.endswith('.exp')):continue
            c+=1
            if c%a.step:continue
            R=parse(h.extractfile(m).read().decode())
            for s in (False,True):
                P=[(i,j,tran(k) if s else k) for i,j,k in R]
                try:verify(P)
                except AssertionError:continue
                seeds.append(P);break
    with open(a.out,'w') as F:
        F.write(str(len(seeds))+'\n')
        for s in seeds:
            F.write(' '.join(str(x) for r in s for x in r)+'\n')
