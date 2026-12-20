"""Exact structured tapes of odd/even stars on one matched 3-mask coordinate profile."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import gzip,sys,json,time,subprocess,hashlib
from sympy import Matrix
from e12_circuit import N
from evaluate_mod_fmm import live
from install_E51_column_aggregate import normalize
from complete_fmm_crop import rows
from lita_square_circuit import build as even_build
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace,construct
from compile_E35_punctured_band_cost import substitute_axis_factored
from exact_linear_tape_quotient import quotient
from optimize_masked_E35_tape_adjoint import pack,run as adjoint
from audit_E35_compiled_tape import run as source_audit
from audit_E35_masked_adjoint_tape_archive import run as reverse_audit
from E35_three_defect_triple_star_masks import archival


def run(cert,even_control):
 t0=time.monotonic();P=json.loads(Path(cert).read_text());masks=[P[k+'_holes']for k in 'ABC'];n=P['shape'][0];d=n//2;N0=n+1;res=[]
 QQ=json.loads(Path(even_control).read_text());G0=[Matrix(P[k])for k in ('short_basis_G0','inner_basis_G1','long_basis_G2')];even=Matrix(construct.basis(d)[1].tolist()).T;G1=[even*Matrix(G)for G in QQ['gauge']];
 def sp(M):return [tuple((i,F(t))for i,t in enumerate(V)if t)for V in M.tolist()]
 for name,G in [('odd',G0),('even',G1)]:
    H=[V.inv().T for V in G];G,H=list(map(sp,G)),list(map(sp,H));report=[];best=None
    cases=['tuned','fused']if name=='odd'else ['base','wide','full']
    for variant in cases:
        if name=='odd':
            fill,sh=explicit_completion(N0,(0,1,2));A,B=rebase(N0);T,O=zip(*(build_map(N0,k,sh,fill,A,B,True,True,set(),tuned=True,fused=variant=='fused')for k in range(3)),strict=True);W=[F(1)]*len(O[0])
        else:_,T,O,W,_,_=even_build(d,variant)
        opts=[]
        for k in range(3):
            Y=[]
            for order in ('left','right'):
                Q,U=substitute_axis_factored(T[k],O[k],n,n,G[k],H[(k+1)%3],frozenset(masks[k]),order)
                R=rows(Q);Y.append((Q,U,tuple(R(i)for i in U)))
            assert Y[0][2]==Y[1][2],('projected factor difference by separable order',name,k)
            opts.append(Y)
        keep=[i for i,R in enumerate(zip(*(V[0][2]for V in opts),strict=True))if all(R)];rank=len(keep);print(name,variant,rank,'physical terms',flush=True)
        if name=='even' and rank>QQ['rank']+10:continue
        candidates=[]
        for k,E in enumerate(opts):
            cand=[]
            for L,(T0,O0,_)in enumerate(E):
                Z=[O0[i]for i in keep];
                if k==2:Z=[(N(T0,w)*W[i]).x for w,i in zip(Z,keep,strict=True)]
                for policy in ('none','signed','projective'):
                    T1,U=(T0,Z)if policy=='none'else quotient(T0,Z,policy=='projective')[:2];reach,c=live(T1,U);rnk=sum(1<=x<=T1.n for x in reach);score=sum(c.values())+(rank-rnk if k==2 else 0);cand.append((score,L,policy,T1,U))
            candidates.append(min(cand,key=lambda g:g[0]))
        cost=sum(p[0]for p in candidates);report.append((rank,cost,variant,[(p[1],p[2])for p in candidates]));print(name,report[-1],time.monotonic()-t0,flush=True)
        if best is None or (rank,cost)<best[:2]:best=rank,cost,variant,candidates
    if not best:continue
    rank,cost,variant,Q=best;st=Path(cert).name.removesuffix('-certificate.json')+f'-{name}-structured-{variant}-m{rank}';P0=[pack(T,O)[0]for _,a,b,T,O in Q];F0=[rows(T)for _,a,b,T,O in Q];R=[]
    for L0 in zip(*(O for _,a,b,T,O in Q),strict=True):
        v=[normalize(f(i))for f,i in zip(F0,L0,strict=True)];w=v[0][0]*v[1][0]*v[2][0];assert w;R.append((w,tuple(j for _,j in v)))
    raw=archival(n,R,st,masks);name0=st+'-live-tape.json.gz';J=dict(FMM_linear_tape_format=1,shape=[n]*3,rank=rank,linear=cost,masks=masks,phases=P0,source_archive=raw['archive'],source_archive_uncompressed_sha256=raw['sha256_uncompressed']);
    with gzip.GzipFile(filename=name0,mode='wb',mtime=0,compresslevel=3)as z:z.write(json.dumps(J,separators=(',',':')).encode())
    source_audit(name0);adjoint(name0);v=name0.removesuffix('.json.gz')+'-lane-adjoint.json.gz';reverse_audit(v);B=json.load(gzip.open(v,'rt'));Y=dict(side=name,rank=rank,raw=raw,tape=v,native=cost,adjoint=B['linear'],counts=B['counts'],tested=report);res.append(Y);print({k:v for k,v in Y.items()if k!='tested'},flush=True)
 Path(Path(cert).name.removesuffix('-certificate.json')+'-structured-matched-tapes.json').write_text(json.dumps(dict(results=res,scope='matched 3 masks and exact same basis pullback and linear quotient/adjoint optimization for odd/even charts, formula layouts differ',seconds=time.monotonic()-t0),indent=2)+'\n')
if __name__=='__main__':run(*sys.argv[1:3])
