"""Concretize a specified corner projection without promoting it to full MM."""
from pathlib import Path
import gzip,sys,json,hashlib,time
from install_E51_column_aggregate import load,read,write
HERE=Path(__file__).resolve().parent

def run(path,legs,tail):
    start=time.monotonic();parent=Path(path);orig=hashlib.sha256()
    with gzip.open(parent,'rb')as f:
        hdr=f.readline();orig.update(hdr);H=hdr.split();assert H[0]==b'FMMQ1';S=tuple(map(int,H[1:4]));n=int(H[4])
        corners=tuple(tail[q]*S[(q+1)%3]+tail[(q+1)%3]if q in legs else -1 for q in range(3));assert all(0<=i<a for i,a in zip(tail,S))
        Q=[];gone=[]
        for i,l in enumerate(f):
            orig.update(l);w,F=read(l);Z=tuple(tuple((i,c)for i,c in v if i!=h)for v,h in zip(F,corners,strict=True))
            if all(Z):Q.append((w,Z))
            else:gone.append(i)
    assert len(Q)+len(gone)==n
    f0='x'.join(map(str,S))+f'_m{len(Q)}_Q_B-E51-punctured-leaf-mask{"".join(map(str,legs))}-tail{"-".join(map(str,tail))}.txt.gz'
    h=hashlib.sha256()
    out=HERE/f0;tmp=out.with_suffix('.partial')
    with open(tmp,'wb')as phys,gzip.GzipFile(filename='',fileobj=phys,mode='wb',mtime=0)as f:
        def put(q):h.update(q);f.write(q)
        put(f'FMMQ1 {" ".join(map(str,S))} {len(Q)}\n'.encode())
        class Sink:
            def write(self,q):put(q)
        s=Sink()
        for w,Z in Q:write(s,w,Z)
    tmp.replace(out)
    td=parent.with_name(parent.name.removesuffix('.txt.gz')+'-tags.json')
    if td.exists():
        tags=json.loads(td.read_text());assert len(tags)==n;Z=set(gone)
        (HERE/(f0.removesuffix('.txt.gz')+'-tags.json')).write_text(json.dumps([t for i,t in enumerate(tags) if i not in Z])+'\n')
    res=dict(shape=S,source=parent.name,original_rank=n,rank=len(Q),source_sha256_uncompressed=orig.hexdigest(),sha256_uncompressed=h.hexdigest(),mask=legs,tail=tail,physical_corner_coefficients=corners,source_terms_eliminated=gone,archive=f0,elapsed=time.monotonic()-start,scope='punctured matrix multiplication tensor only, not a decomposition of the full tensor')
    (HERE/(f0.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(res,indent=2)+'\n');print({k:v for k,v in res.items()if k!='source_terms_eliminated'},flush=True)
if __name__=='__main__':run(sys.argv[1],tuple(map(int,sys.argv[2])),tuple(map(int,sys.argv[3].split(','))))
