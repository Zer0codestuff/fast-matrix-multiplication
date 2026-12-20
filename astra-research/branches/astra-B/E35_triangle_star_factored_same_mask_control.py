"""Brent-pinned no-potential/no-pair predecessor in the same factored pipeline."""
from pathlib import Path
import gzip,time,json,sys
from itertools import product
from E35_odd_triangle_star_potential_materialize import run as produce, verify
from e12_circuit import N
from complete_fmm_crop import rows
from install_E51_column_aggregate import normalize,norm
from exact_linear_tape_quotient import quotient
from evaluate_mod_fmm import live
from optimize_masked_E35_tape_adjoint import pack,run as adjoint
from audit_E35_compiled_tape import run as source_audit
from audit_E35_masked_adjoint_tape_archive import run as reverse_audit
def run(d,s,w,u):
    t0=time.monotonic();D=produce(d,s,analytic_pairs=True,c_only=True,cohort=True,cohort_width=w,b_band=u,return_tapes=True);S=D['shape'];G=D['before_tapes'];L=D['before_lineages'];XI=D['raw_index'];M=D['physical_masks'];raw=D['before_final'];r=len(raw)
    idx=sorted((k,XI[g])for g,(k,_)in L.items());assert [k for k,_ in idx]==list(range(r));D0=[]
    for p,(T,O)in enumerate(G):
        U=tuple(O[j]for _,j in idx);winner=None
        for tag in ('none','signed','projective'):
            F,V=(T,U)if tag=='none'else quotient(T,U,tag=='projective')[:2]
            reachable,counts=live(F,V);cost=sum(counts.values())+(r-sum(1<=x<=F.n for x in reachable) if p==2 else 0)
            if winner is None or cost<winner[0]:winner=(cost,F,V,tag)
        print(p,winner[0],winner[3],time.monotonic()-t0,flush=True);D0.append(winner)
    fmt=[(rows(G),O)for _,G,O,_ in D0];U=[]
    def can(w,Z):
        P=[]
        for W in Z:
            X,s=norm(W);w*=s;P.append(X)
        return w,tuple(P)
    for j in range(r):
        X=[normalize(L(O[j]))for L,O in fmt];w=X[0][0]*X[1][0]*X[2][0];U.append((w,tuple(tuple(V)for _,V in X)))
    assert all(can(*a)==can(*b)for a,b in zip(raw,U,strict=True))
    stem=Path(D['before_archive']['archive']).name.removesuffix('.txt.gz')+'-matched-predecessor';Z=verify(S,U,stem,M)
    name=stem+'-live-tape.json.gz';C=dict(FMM_linear_tape_format=1,shape=S,rank=r,linear=sum(v[0]for v in D0),masks=[sorted(z)for z in M],phases=[pack(T,O)[0]for _,T,O,_ in D0],source_archive=Z['archive'],source_archive_uncompressed_sha256=Z['sha256_uncompressed'])
    with gzip.GzipFile(filename=name,mode='wb',mtime=0,compresslevel=3)as z:z.write(json.dumps(C,separators=(',',':')).encode())
    source_audit(name);adjoint(name);rev=name.removesuffix('.json.gz')+'-lane-adjoint.json.gz';reverse_audit(rev);J=json.load(gzip.open(rev,'rt'))
    R=dict(shape=S,rank=r,linear=J['linear'],counts=J['counts'],tape=rev,physical=Z,seconds=time.monotonic()-t0,matched_candidate=D['archive'])
    Path(stem+'-ledger.json').write_text(json.dumps(R,indent=2)+'\n');print(R,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
