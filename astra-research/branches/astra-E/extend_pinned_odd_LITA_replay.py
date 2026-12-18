"""Exact streaming specialization beyond the pinned odd-LITA executable range."""
from pathlib import Path
from time import perf_counter
from fractions import Fraction as F
from math import gcd,lcm
import gzip,hashlib,json,sys
from five_cut_transport import HERE,ROOT,construct
from merge_weighted_pairs_exact import write


def run(n):
    start=perf_counter();U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True)
    def allow(k):
        if type(k) is not int or k<9 or not k%2:raise ValueError('integer odd dimension at least 9')
    U._check_dimension=allow
    R=U.lita_odd_rank(n);sha=hashlib.sha256();f=HERE/f'{n}x{n}x{n}_m{R}_Q_odd_LITA_extension.txt.gz';out={};i=0
    with gzip.GzipFile(filename=str(f),mode='wb',mtime=0,compresslevel=5) as z:
        def put(b):sha.update(b);z.write(b)
        put(f'FMMQ1 {n} {n} {n} {R}\n'.encode())
        for E in U.iter_terms(n,out):
            v=F(1);J=[]
            for T,h in E:
                c=gcd(*T.values());assert c;v*=F(c,h);J.append([(i,a//c) for i,a in sorted(T.items()) if a])
            L=[v.numerator,v.denominator]
            for j in J:L.extend([len(j),*(x for q in j for x in q)])
            put((' '.join(map(str,L))+'\n').encode());i+=1
            if i%5000==0:print('terms',i,'seconds',round(perf_counter()-start,1),flush=True)
    assert i==R
    A=dict(n=n,rank=R,source='pinned odd LITA relaxing only upper input guard in memory',statistics=out,sha256_uncompressed=sha.hexdigest(),artifact=f.name)
    (HERE/f'E34-extended-odd-LITA-n{n}-certificate.json').write_text(json.dumps(A,indent=2)+'\n');print(A,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
