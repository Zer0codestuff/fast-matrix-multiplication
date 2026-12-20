"""One-core graph circuits after exact common-leg row reduction, without densifying."""
from collections import defaultdict
from pathlib import Path
from fractions import Fraction as F
import gzip,sys,json,time
from e12_circuit import N
from complete_fmm_crop import rows
from install_E51_column_aggregate import normalize,norm
from compress_projected_common_leg import coords
from compile_E35_mixed_half_arithmetic import prepare,programs,check
from evaluate_mod_fmm import live
from E35_odd_triangle_star_potential_materialize import verify
from optimize_masked_E35_tape_adjoint import pack,run as adjoint
from audit_E35_compiled_tape import run as source_audit
from audit_E35_masked_adjoint_tape_archive import run as reverse_audit

def compress(T,O):
    R=[rows(t)for t in T]
    def normalize_nodes(X):
        N0=[normalize(r(x.x))for r,x in zip(R,X,strict=True)]
        if not all(q for q,_ in N0):return
        w=F(1);V0=[]
        for X0,(s,V)in zip(X,N0):
            w*=s;V0.append((tuple(V),X0/s))
        return w,tuple(V0)
    U=[]
    for O0 in zip(*O,strict=True):
        W=normalize_nodes(tuple(N(t,x)for t,x in zip(T,O0,strict=True)))
        assert W;U.append(W)
    def common_pair(X,k,q,r):
        B,C=coords([V[q][0]for w,V in X])
        nodes={}
        for w,V in X:nodes.setdefault(V[q][0],V[q][1])
        W=[T[r].zero for _ in B]
        for (u,Y),Q in zip(X,C,strict=True):
            for j,c in Q.items():W[j]+=u*c*Y[r][1]
        A=[]
        for Y,x in zip(B,W,strict=True):
            c,V=normalize(R[r](x.x))
            if not c:continue
            u=[None]*3;u[k]=X[0][1][k];u[q]=Y,nodes[Y];u[r]=tuple(V),x/c
            A.append((c,tuple(u)))
        return A
    h=[]
    for sweep in range(5):
      before=len(U)
      for k in range(3):
        q,r=(k+1)%3,(k+2)%3;G=defaultdict(list)
        for w,V in U:
            z,c=norm(V[k][0]);V=list(V);V[k]=(z,V[k][1]/c);G[z].append((w*c,V))
        W=[]
        for X in G.values():
            if len(X)<2:W.extend(X);continue
            A=common_pair(X,k,q,r)
            if len(A)==len(X):A=common_pair(X,k,r,q)
            if len(A)<len(X):A=common_pair(A,k,r,q)
            W.extend(A if len(A)<len(X) else X)
        h.append(len(U)-len(W));U=W
      if len(U)==before:break
    P=[[],[],[]]
    for w,V in U:
        for i,(Y,o)in enumerate(V):P[i].append((o*w if i==1 else o).x)
    return U,P,h

def run(d,m,h):
    t0=time.monotonic();D=prepare(d,m,h);S,V,M,*_=D;T=D[8];A=[]
    for bc in (False,True):
        before,O=programs(d,m,h,D,bc,bc);U,P,changes=compress(T,O);r=len(U)
        stages=[]
        for a,(t,g)in enumerate(zip(T,P)):
            used,c=live(t,g);n=sum(1<=x<=t.n for x in used)
            stages.append(dict(add_sub=c['A']+(r-n if a==2 else 0),nonunit=c['S']))
        score=sum(sum(V.values())for V in stages)
        checks=[(p,check(S,M,T,P,p,2501+k))for k,p in enumerate((65521,65519,65497))]
        stem='x'.join(map(str,S))+f'_m{r}_Q_B-E35-MIXED-HALF{h}-COMPILED-COMMON-CSE-m{m}'+('-bulk-moments'if bc else '-local')
        def canonical(w,V):
            U=tuple(norm(x)for x in V)
            for x,c in U:w*=c
            return w,tuple(x for x,c in U)
        raw=[];R=[rows(t)for t in T]
        for (u,Y),at in zip(U,zip(*P,strict=True),strict=True):
            X=[normalize(r(i))for r,i in zip(R,at,strict=True)]
            w=X[0][0]*X[1][0]*X[2][0];V=tuple(tuple(v)for c,v in X)
            assert canonical(w,V)==canonical(u,tuple(v for v,o in Y))
            raw.append((w,V))
        Q=verify(S,raw,stem,M)
        tape=stem+'-live-tape.json.gz';C=dict(FMM_linear_tape_format=1,shape=S,rank=r,linear=score,masks=[sorted(z)for z in M],phases=[pack(t,W)[0]for t,W in zip(T,P,strict=True)],source_archive=Q['archive'],source_archive_uncompressed_sha256=Q['sha256_uncompressed'])
        with gzip.GzipFile(filename=tape,mode='wb',mtime=0,compresslevel=3)as z:z.write(json.dumps(C,separators=(',',':')).encode())
        source_audit(tape);adjoint(tape);rev=tape.removesuffix('.json.gz')+'-lane-adjoint.json.gz';reverse_audit(rev);R0=json.load(gzip.open(rev,'rt'))
        Z=dict(bulk=bc,rank=r,flattened_linear=score,linear=R0['linear'],counts=R0['counts'],tape=rev,stages=stages,checks=checks,physical=Q,compression=changes,before=before,seconds=time.monotonic()-t0);A.append(Z);print({k:v for k,v in Z.items()if k not in ('physical','before')},flush=True)
    Path(f'B-E35-MIXED-HALF{h}-COMPOUNDED-ARITHMETIC-d{d}-m{m}-moments.json').write_text(json.dumps(A,indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
