"""Project earlier exact same A/B/C incidence gauge onto additionally missing C rows."""
from pathlib import Path
import json,gzip,sys,subprocess,hashlib,time
from install_E51_column_aggregate import load,read,normalize,write

def run(T0,F0,label="previous-triple-gauge-with-C4x3"):
 J=json.loads(Path(F0).read_text());masks=[frozenset(J[k+'_holes'])for k in 'ABC'];assert len(masks[2])>8
 with gzip.open(T0,'rt')as f:S,r=load(f);U=tuple(read(l)for l in f)
 assert tuple(J['shape'])==S
 rows=[];zeros=[]
 for i,(w,W)in enumerate(U):
    F,G=zip(*(normalize({p:z for p,z in R if p not in masks[k]})for k,R in enumerate(W)),strict=True)
    if all(F):rows.append((w*F[0]*F[1]*F[2],G))
    else:zeros.append(i)
 a,b,c=S;n=len(rows);stem=f'{a}x{b}x{c}_m{n}_Q_B-E35-{label}-same-masks'
 f1=stem+'.txt.gz'
 h=hashlib.sha256()
 with gzip.GzipFile(filename=f1,mode='wb',mtime=0,compresslevel=3)as z:
    def put(q):h.update(q);z.write(q)
    class Sink:
        def write(self,q):put(q)
    put(f'FMMQ1 {a} {b} {c} {n}\n'.encode())
    for w,G in rows:write(Sink(),w,G)
 cmd=['./verify_staircase_FMMQ.run',f1,*(f'{k}:{i}'for k,V in enumerate(masks)for i in sorted(V))]
 result=subprocess.check_output(cmd,text=True);R=json.loads(result);assert R['violations']==0
 Out=dict(source=T0,target_certificate=F0,rank=n,previous_full_rank=r,additional_zeros=zeros,sha256_uncompressed=h.hexdigest(),verification=R,archive=f1)
 Path(stem+'-certificate.json').write_text(json.dumps(Out,indent=2)+'\n');print(Out,flush=True)
if __name__=='__main__':run(*sys.argv[1:])
