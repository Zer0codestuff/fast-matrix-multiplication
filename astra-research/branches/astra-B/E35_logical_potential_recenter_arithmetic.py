"""Recenter lower/upper C rows with the exact logical-potential gauge."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import gzip,sys,json,time,subprocess,hashlib
from E35_logical_potential_exact import data,certify
from complete_fmm_crop import rows
from compile_E35_punctured_band_cost import substitute
from exact_linear_tape_quotient import quotient
from evaluate_mod_fmm import live
from install_E51_column_aggregate import normalize,write
from optimize_masked_E35_tape_adjoint import pack

def run(d,subset=None):
 c=2*d+1;a=b=c-1;S=(a,c,c);m=2*d+1;L=d-1
 path=Path(f'B-E35-LOGICAL-POTENTIALS-EXACT-d{d}-leg2-defect1.json')
 if not path.exists():certify(d,2)
 assert json.loads(path.read_text())['verified_exact'];t0=time.monotonic();_,tags,ABC=data(d,2,1);D=[];Q=[]
 for k,(A,O)in enumerate(ABC[:2]):
    R=rows(A);D.append([R(x)for x in O]);Q.append((A,O))
 T1,O1=ABC[2];n0=S[2]*S[0];A0=[((i,F(1)),)for i in range(n0)];b0=[i for i,G in enumerate(zip(*D,strict=True))if all(G)]
 rr=[(0,0)]+[(tag,h)for tag in (0,1)for h in (range(1,d)if subset is None else subset)];plans=[];best=None
 for tag,h in rr:
    l=(()if not h else ((d,1),)if h==L else ((d,1),(d+h,-1)))
    u=tuple((i,-1 if i<L else 1)for i in range(d))if h==L else ((h,1),)
    W=dict(l)
    if tag:
        for i,k in u:W[i]=W.get(i,0)-k
    shifts=[]
    for j in range(d):
        lam=tuple((d+i,-1 if i<L else 1)for i in range(d))if j==L else ((d+j,1),)
        shifts.append(tuple((i*a+b,F(x*y))for i,x in W.items()if x for b,y in lam))
    T,O=substitute(T1,O1,n0,[*A0,*[()for _ in range(d)],*shifts,()]);F0=rows(T);C=[F0(x)for x in O];kept=[i for i in b0 if C[i]];rank=len(kept);choices=[];cost=0
    for k,(T0,O0)in enumerate([*Q,(T,O)]):
        z=[O0[i]for i in kept];V=[]
        for mode in ('none','signed','projective'):
            R,X=(T0,z)if mode=='none'else quotient(T0,z,mode=='projective')[:2];U,M=live(R,X);rnk=sum(1<=x<=R.n for x in U);v0=sum(M.values())+(rank-rnk if k==2 else 0);V.append((v0,R,X,mode))
        R,X,Y,mode=min(V,key=lambda e:e[0]);cost+=R;choices.append((X,Y,mode))
    plans.append(dict(h=h,kind=tag,rank=rank,linear=cost,modes=[z[2]for z in choices]));print(plans[-1],'seconds',round(time.monotonic()-t0,2),flush=True)
    if best is None or (rank,cost)<(best[0],best[1]):best=(rank,cost,h,tag,kept,C,choices)
 r,cost,h,tag,kept,C,choices=best;name=f'{S[0]}x{S[1]}x{S[2]}_m{r}_Q_B-E35-LOGICAL-POTENTIAL-RECENTER-{tag}-{h}';Z=[];tape=[pack(T,O)[0]for T,O,v in choices];archive=name+'.txt.gz';digest=hashlib.sha256()
 with gzip.GzipFile(filename=archive,mode='wb',mtime=0,compresslevel=3)as z:
    class Sink:
        def write(self,q):digest.update(q);z.write(q)
    O=Sink();O.write((' '.join(map(str,('FMMQ1',*S,r)))+'\n').encode());
    for i in kept:
        W,Q0=zip(*(normalize(X)for X in [D[0][i],D[1][i],C[i]]),strict=True);write(O,W[0]*W[1]*W[2],Q0)
 v=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',archive],text=True);V=json.loads(v);assert V['violations']==0;Path(name+'.verify.log').write_text(v)
 payload=dict(FMM_linear_tape_format=1,shape=S,rank=r,linear=cost,masks=[[],[],[]],phases=tape,source_archive=archive,source_archive_uncompressed_sha256=digest.hexdigest(),proof=path.name)
 with gzip.GzipFile(filename=name+'-live-tape.json.gz',mode='wb',mtime=0,compresslevel=3)as z:z.write(json.dumps(payload,separators=(',',':')).encode())
 J=dict(shape=S,winner=dict(rank=r,linear=cost,h=h,kind=tag),old=plans[0],archive=archive,tape=name+'-live-tape.json.gz',verification=V,plans=plans,seconds=time.monotonic()-t0)
 Path(name+'-arithmetic.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k!='plans'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(',')))if len(sys.argv)>2 else None)
