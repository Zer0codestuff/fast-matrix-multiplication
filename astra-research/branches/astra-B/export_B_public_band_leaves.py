"""Reproducibly convert hash-pinned public rational leaves to FMMQ1."""
from pathlib import Path
from fractions import Fraction as F
import gzip,hashlib,json,sys
from math import gcd,lcm,prod
P=Path(__file__).resolve().parent
SOURCES={
'15x16x17_r2310-He-public-source.json.gz':('80fda7202c31a6515949d8d40a7dcd52392831f3f213fd19b5ee0860af8391af','https://raw.githubusercontent.com/heht24-cyber/fmm-oblique-records/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd/schemes_large/15x16x17_m2310_Q.json.gz'),
'14x15x21_r2608-Orly-public-source.json':('66fd0b4ca34971f9e8bdd83718c90f263b57b8b24f05781297be25c9d7ff6aa2','https://raw.githubusercontent.com/avivorly/matmul-explicit-schemes/main/r17/14x15x21-r2608.json')}
def normalized(V):
    V=sorted((int(i),F(v))for i,v in V if v)
    assert V and len(set(i for i,v in V))==len(V)
    d=lcm(*(q.denominator for i,q in V));W=[(i,int(v*d))for i,v in V];h=gcd(*(q for i,q in W))
    if W[0][1]<0:h=-h
    return F(h,d),tuple((i,v//h)for i,v in W)
def go(name):
    h,url=SOURCES[name];body=(P/name).read_bytes();assert hashlib.sha256(body).hexdigest()==h
    J=json.loads(gzip.decompress(body)if name.endswith('.gz')else body)
    shape=tuple(J['n']);n=J['m']
    def row(j,k):
        X=J[k+'_sparse']
        if not isinstance(X,list):
            return tuple(zip(X[str(j)]['i'],X[str(j)]['c'],strict=True))
        # He indexes output W in A-row × B-column order; FMMQ is trace-oriented.
        return tuple(((i%shape[2])*shape[0]+i//shape[2],v)for i,v in X[j])if k=='w'else X[j]
    G=hashlib.sha256();out=P/('x'.join(map(str,shape))+f'_m{n}_Q_B-pinned-band-leaf.txt.gz')
    with gzip.GzipFile(filename=str(out),mode='wb',mtime=0,compresslevel=3)as z:
        def line(Q):
            L=(' '.join(map(str,Q))+'\n').encode();z.write(L);G.update(L)
        line(('FMMQ1',*shape,n))
        for j in range(n):
            W,T=zip(*(normalized(row(j,k))for k in 'uvw'),strict=True);w=prod(W)
            assert w and all(0<=i<shape[k]*shape[(k+1)%3]for k,V in enumerate(T)for i,_ in V)
            line([w.numerator,w.denominator,*[n for V in T for n in [len(V),*(q for e in V for q in e)]]])
    return dict(shape=shape,rank=n,source=name,url=url,source_sha256=h,archive=out.name,sha256_uncompressed=G.hexdigest())
if __name__=='__main__':
    A=[go(name)for name in SOURCES]
    (P/'B-PUBLIC-BAND-LEAF-PROVENANCE.json').write_text(json.dumps(A,indent=2)+'\n')
    print(A,flush=True)
