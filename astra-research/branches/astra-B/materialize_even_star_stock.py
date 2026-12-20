"""Stream the even LITA stock identity (no dense intermediate) from pinned local source."""
from pathlib import Path
from fractions import Fraction as F
from compile_E35_odd_steiner import ROOT,construct
from install_E51_column_aggregate import write,normalize
import gzip,sys,json,hashlib,time

def run(n):
    p=ROOT/'.local/ref/lita.py';U=construct.read_lita(p);U._check_dimension=lambda n:None;D=U._Lift(n);rank=U.lita_rank(n);name=f'{n}x{n}x{n}_m{rank}_Q_B-EVEN-STAR-stock.txt.gz';h=hashlib.sha256();cnt=0;t=time.monotonic()
    with gzip.GzipFile(filename=name,mode='wb',mtime=0,compresslevel=3)as z:
        class Sink:
            def write(self,q):h.update(q);z.write(q)
        O=Sink();O.write(f'FMMQ1 {n} {n} {n} {rank}\n'.encode());
        for f in (U._triangles,U._ordinary_edges,U._boundary_edges,U._center):
            for T in f(D):
                W=[];q=F(1)
                for X in T:
                    p0,V=normalize({int(k):F(y,X.denominator)for k,y in X.numerators.items()});q*=p0;W.append(V)
                assert q;write(O,q,W);cnt+=1
            print(f.__name__,cnt,time.monotonic()-t,flush=True)
    assert cnt==rank;P=dict(shape=[n]*3,rank=rank,archive=name,source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),sha256_uncompressed=h.hexdigest(),scope='pinned stock formula streamed and output normalizations exact; direct verifier is a separate step');Path(name.removesuffix('.txt.gz')+'-certificate.json').write_text(json.dumps(P,indent=2)+'\n');print(P,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
