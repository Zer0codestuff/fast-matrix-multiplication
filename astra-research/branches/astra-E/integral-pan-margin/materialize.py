#!/usr/bin/env python3
from pathlib import Path
import math,sys,json,hashlib,gzip
from margin import Tape
from orbits import fval
h=int(sys.argv[1]);f=sys.argv[2];out=Path(sys.argv[3])
R=json.load(open(Path(__file__).with_name('orbit-ledger.json')))[f]
n=fval(R['orbits'],h);T=Tape(h,[[int(f[2*i+b])for b in range(2)]for i in range(3)])
assert T.n==[4*h+p for p in R['profile']]
A=hashlib.sha256();sizes=[0,0,0];count=0
with open(out,'wb')as g,gzip.GzipFile(fileobj=g,filename='',mode='wb',mtime=0,compresslevel=1)as b:
    header=' '.join(map(str,('FMMQ1',*T.n,n)))+'\n'
    b.write(header.encode())
    for s,U in T.rows():
        assert abs(s)==1
        L=[s,1]
        for j,V in enumerate(U):
            assert V
            L.append(len(V));sizes[j]+=len(V)
            for i,v in sorted(V.items()):
                assert abs(v)==1
                L.extend((i,v))
        w=(' '.join(map(str,L))+'\n').encode()
        b.write(w);A.update(w);count+=1
assert n==count
print(json.dumps(dict(profile=f,n=T.n,products=n,nnz_by_leg=sizes,
 artifact_sha=hashlib.file_digest(open(out,'rb'),'sha256').hexdigest(),
 body_sha=A.hexdigest(),file=str(out)),sort_keys=True))
