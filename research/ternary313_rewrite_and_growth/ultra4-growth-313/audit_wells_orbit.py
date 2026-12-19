"""Independent direct-factor audit of Wells lower and concrete finite-controller upper.
No sparse monomial dictionary, no Newton iteration, no use of gauge.py.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,gzip,math,json
P=Path(__file__).parent
def run():
    archive=P.parent/'astra-C'/'7x7x9_m313_public_input_Q.txt.gz';raw=gzip.decompress(archive.read_bytes());pro=json.loads((P/'upstream313.json').read_text())
    assert hashlib.sha256(raw).hexdigest()==pro['local_uncompressed_sha256'] and pro['termwise_projective_multiset_equal']==313
    doc=json.loads((P/'wells313.json').read_text());cert=doc['integer_scaled_certificate']
    gauges=iter(Q(a,b) for a,b in doc['gauges']);n=(7,7,9);scales=[[Q(1)]+[next(gauges) for _ in range(m-1)] for m in n];assert next(gauges,None) is None
    F=Q(0);g=[[Q(0) for _ in range(m)] for m in n];cs=[[[0,0] for _ in range(m)] for m in n]
    lines=raw.decode().splitlines();assert lines.pop(0)=='FMMQ1 7 7 9 313'
    for l in lines:
        tokens=list(map(int,l.split()));w=abs(9*tokens.pop(0)//tokens.pop(0));mats=[]
        for k,m in enumerate(n):
            p=n[(k+1)%3];flat={};nnz=tokens.pop(0)
            for _ in range(nnz):
                i,j=divmod(tokens.pop(0),p);flat[i,j]=abs(tokens.pop(0))*(w if k==2 else 1)
            mats.append(flat)
        assert not tokens
        scaled=[{(i,j):v*scales[k][i]/scales[(k+1)%3][j] for (i,j),v in mat.items()} for k,mat in enumerate(mats)]
        norms=[sum(x.values()) for x in scaled];F+=math.prod(norms)
        for k,mat in enumerate(scaled):
            t=(k+1)%3;factor=norms[t]*norms[(k+2)%3]
            for (i,j),v in mat.items():g[k][i]+=factor*v;g[t][j]-=factor*v
        for k,m in enumerate(n):
            # Choose i != anchor on this physical index and match both other
            # index pairs exactly. This directly counts pure +/- log-coordinate monomials.
            A,B,C=[mats[(k+j)%3] for j in range(3)]
            for (j,h),v in B.items():
                a0=A.get((0,j),0);b0=C.get((h,0),0)
                for i in range(1,m):
                    cs[k][i][0]+=A.get((i,j),0)*v*b0;cs[k][i][1]+=a0*v*C.get((h,i),0)
    grad=[v for x in g for v in x[1:]]
    curv=[2*math.isqrt(a*b) for x in cs for a,b in x[1:]]
    assert curv==cert['coordinate_curvatures'] and grad==[Q(*x) for x in cert['exact_gradient']]
    lower=(F-sum(t*t/(2*m) for t,m in zip(grad,curv)))/(9*63)
    assert lower==Q(*cert['certified_mass_lower'])/(9*63)
    upper=Q(*json.loads((P/'envelope313.json').read_text())['upper_suffix_certificates']['3']['ratio'])
    assert lower/upper>Q(12446,1000)
    print('Independent factor contraction + Hessian audit passed; Wells / ternary controller > 12.446.')
if __name__=='__main__':run()
