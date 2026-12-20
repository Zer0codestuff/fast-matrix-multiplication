"""Fair generic pair-CSE budget on same-rank, same-mask physical witnesses."""
from pathlib import Path
from fractions import Fraction as F
import gzip,json,time,sys,hashlib
from rectangular_cse import optimize
from install_E51_column_aggregate import load,read
from optimize_masked_E35_tape_adjoint import pack,run as adjoint
from audit_E35_compiled_tape import run as source_audit
from audit_E35_masked_adjoint_tape_archive import run as reverse_audit
from e12_circuit import Tape

def run(cert):
    t0=time.monotonic();p=Path(cert);J=json.loads(p.read_bytes());src=Path(J['physical']['archive']);M=[J[v+'_holes']for v in 'ABC'];stem=src.name.removesuffix('.txt.gz');hash0=hashlib.sha256(gzip.open(src,'rb').read()).hexdigest();assert hash0==J['physical']['sha256_uncompressed']
    with gzip.open(src,'rt')as f:S,r=load(f);U=list(map(read,f));assert r==len(U)
    ns=[S[i]*S[(i+1)%3]for i in range(3)];weights=[w for w,_ in U];result=[]
    for mode in (1,2):
        X=[]
        for k,n in enumerate(ns):
            W=[[(j,int(c))for j,c in V[k]]for _,V in U]
            assert all(abs(c)<2**62 and c for V in W for _,c in V)
            L=optimize(W,n,mode,2);T=Tape(n);lanes=[T.atom(i)for i in range(n)]
            for a,b,x,y in L['helpers']:lanes.append(x*lanes[a]+y*lanes[b])
            O=[sum((c*lanes[j]for j,c in Q),T.zero)for Q in L['final_rows']]
            P=[sg*O[i]for i,sg in L['aliases']]
            if k==1:P=[v*w for v,w in zip(P,weights,strict=True)]
            X.append(pack(T,tuple(q.x for q in P)))
            print(mode,k,X[-1][1],time.monotonic()-t0,flush=True)
        counts=[D for _,D in X];cost=sum(sum(D.values())for D in counts)+r-sum(1<=j<=ns[2] for j in __import__('evaluate_mod_fmm').live(T,tuple(q.x for q in P))[0]);tape=stem+f'-generic-cse{mode}-live-tape.json.gz'
        C=dict(FMM_linear_tape_format=1,shape=S,rank=r,linear=cost,masks=M,phases=[D for D,_ in X],source_archive=src.name,source_archive_uncompressed_sha256=hash0)
        with gzip.GzipFile(filename=tape,mode='wb',mtime=0,compresslevel=3)as z:z.write(json.dumps(C,separators=(',',':')).encode())
        source_audit(tape);adjoint(tape);rev=tape.removesuffix('.json.gz')+'-lane-adjoint.json.gz';reverse_audit(rev);D=json.load(gzip.open(rev,'rt'))
        result.append(dict(mode=mode,rank=r,linear=D['linear'],counts=D['counts'],tape=rev))
    O=dict(shape=S,products=r,results=result,certificate=cert,seconds=time.monotonic()-t0,scope='same modes1/2 exact generic input+CSE pipeline and exact output lane compiler, same explicit holes, independently replayed every live rational factor; no timing claim')
    Path(stem+'-generic-CSE-matched-ledger.json').write_text(json.dumps(O,indent=2)+'\n');print(O,flush=True)
if __name__=='__main__':run(sys.argv[1])
