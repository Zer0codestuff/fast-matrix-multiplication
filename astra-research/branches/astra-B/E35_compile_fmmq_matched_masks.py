"""Same exact CSE, scalar transfer and factored reverse tape for all masked witnesses."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import gzip,sys,json,time,subprocess,hashlib
from e12_circuit import Tape,N
from evaluate_mod_fmm import live
from install_E51_column_aggregate import load,read
from rectangular_cse import optimize
from optimize_masked_E35_tape_adjoint import pack,run as adjoint
from audit_E35_compiled_tape import run as source_audit
from audit_E35_masked_adjoint_tape_archive import run as reverse_audit


def compile(V,n,mode):
 J=optimize(V,n,mode,2);T=Tape(n);P=[T.atom(i)for i in range(n)]
 for i,j,c,d in J['helpers']:P.append(c*P[i]+d*P[j]);
 K=[sum(c*P[i]for i,c in R)for R in J['final_rows']];O=tuple((s*K[j]).x for j,s in J['aliases']);return T,O


def run(cert,files):
 t0=time.monotonic();P=json.loads(Path(cert).read_text());masks=[P[k+'_holes']for k in 'ABC'];results=[]
 for p in map(Path,files):
    with gzip.open(p,'rt')as f:S,r=load(f);U=list(map(read,f));assert len(U)==r
    DD=[tuple(tuple(V[k])for _,V in U)for k in range(3)];W=[w for w,_ in U];n=[S[k]*S[(k+1)%3]for k in range(3)];C=[]
    for k in range(3):
        H=[compile(DD[k],n[k],s)for s in (1,2)];C.append(H)
    best=None;log=[]
    for B in product((0,1),repeat=3):
        T,O=zip(*(C[k][b]for k,b in enumerate(B)),strict=True)
        for k in range(3):
            X=list(O);X[k]=tuple((N(T[k],i)*w).x for i,w in zip(O[k],W,strict=True));D=[pack(Q,V)for Q,V in zip(T,X,strict=True)];cnt=sum(sum(q.values())for _,q in D);adj=r-sum(1<=j<=T[2].n for j in live(T[2],X[2])[0]);cost=cnt+adj;log.append((B,k,cost));
            if best is None or cost<best[0]:best=cost,B,k,D
    cost,mode,target,D=best;name=p.name.removesuffix('.txt.gz')+'-matched-live-tape.json.gz';H=hashlib.sha256(gzip.open(p,'rb').read()).hexdigest();J=dict(FMM_linear_tape_format=1,shape=S,rank=r,linear=cost,masks=masks,phases=[j for j,_ in D],source_archive=p.name,source_archive_uncompressed_sha256=H)
    with gzip.GzipFile(filename=name,mode='wb',mtime=0,compresslevel=3)as z:z.write(json.dumps(J,separators=(',',':')).encode())
    source_audit(name);adjoint(name);a=name.removesuffix('.json.gz')+'-lane-adjoint.json.gz';reverse_audit(a);Z=json.load(gzip.open(a,'rt'));Y=dict(archive=p.name,native_cost=cost,weights_in_phase=target,CSE_modes=mode,adjoint=Z['linear'],counts=Z['counts'],tape=a,all_examined=log);results.append(Y);print({k:v for k,v in Y.items()if k!='all_examined'},flush=True)
 L=dict(uniform_masks_source=cert,results=results,scope='same signed/proportional pair CSE, weight placement and exact adjoint ledger; not algorithmic optimum or CPU timing',seconds=time.monotonic()-t0);name=Path(cert).name.removesuffix('-certificate.json')+'-matched-tapes-cost.json';Path(name).write_text(json.dumps(L,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2:])
