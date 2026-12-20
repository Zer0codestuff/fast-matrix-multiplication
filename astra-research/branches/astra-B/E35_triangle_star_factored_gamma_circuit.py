"""Re-anchor Gamma_B before face lifts, with a factored exact pair-receiver circuit."""
from pathlib import Path
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
import sys,json,time,gzip
from e12_circuit import N
from complete_fmm_crop import rows
from evaluate_mod_fmm import live
from E35_odd_triangle_star_potential_materialize import run as produce, verify
from compile_E35_punctured_band_cost import substitute
from exact_linear_tape_quotient import quotient
from optimize_masked_E35_tape_adjoint import pack,run as adjoint
from audit_E35_compiled_tape import run as source_audit
from audit_E35_masked_adjoint_tape_archive import run as reverse_audit
from install_E51_column_aggregate import normalize,norm

def run(d,s,w,u):
    t0=time.monotonic();D=produce(d,s,analytic_pairs=True,c_only=True,cohort=True,cohort_width=w,b_band=u,return_tapes=True);S=D['shape'];src=D['source'];M=D['physical_masks'];raw=D['raw_terms'];tag=D['raw_lineages'];Id=D['raw_index'];rel=D['relations'];Y=D['potential_maps'];J=D['tapes'];T=len(raw);g0=D['gamma_coefficients'];a0=next(a for a in src['analytic_extra'] if a['label']=='gamma')['pivot'];gi=tag[a0][0];rx={j:Id[g]for g,(j,_)in tag.items()};scale={j:x for _,(j,x) in tag.items()}
    active=tuple(sorted(set(range(T))-{i for i,L in rel}));rank=len(active);assert rank==src['rank']
    Corr={j:[] for j in active}
    def canonical(w,V):
        X=[norm(Q)for Q in V]
        for _,c in X:w*=c
        return w,tuple(y for y,_ in X)
    run0=[]
    for early,mix in ((False,False),(True,False),(True,True)):
        I=list(J);q={j:[]for j in active}
        if early:
            G,V,nb,mp=D['gamma_sys'];i0=Id[a0];qq=g0[i0];assert qq
            fix=tuple((j,-x/qq)for j,x in sorted(Y[1][i0].items()));I[1]=substitute(G,V,nb,[*mp,fix])
        for i,E in rel:
            if early and i==gi:continue
            for j,c in E:q[j].append((i,c*scale[i]/scale[j]))
        Lane=[[N(G,V[rx[j]])for j in range(T)]for G,V in I];Z=[tuple() for _ in range(3)]
        for k in range(3):
            X=Lane[k]
            if k==1:X=[X[j]+sum(c*X[i]for i,c in q[j]) if j in q else X[j]for j in range(T)]
            Z[k]=list(X)
        if mix:
            for i,j in product(src['cutset'],repeat=2):
                if i==j:continue
                h=tag.get(('edge',(i,j),1));l=tag.get(('edge',(i,j),6))
                if not h or not l:continue
                a,b=h[0],l[0];assert a in active and b in active
                CC=rows(I[2][0]);assert CC(Z[2][a].x)==CC(Z[2][b].x)
                Z[0][a]+=Z[0][b];Z[1][b]-=Z[1][a]
        choices=[]
        for k in range(3):
            G=I[k][0];O=[Z[k][j].x for j in active];best=None
            for tag0 in ('none','signed','projective'):
                H,Q=(G,O)if tag0=='none'else quotient(G,O,tag0=='projective')[:2]
                used,n=live(H,Q);score=sum(n.values())+(rank-sum(1<=x<=H.n for x in used)if k==2 else 0)
                if best is None or score<best[0]:best=(score,H,Q,tag0)
            choices.append(best);print(early,mix,k,best[0],best[3],time.monotonic()-t0,flush=True)
        M0=[];XZ=[(rows(H),Q)for _,H,Q,_ in choices]
        for t in range(rank):
            XX=[normalize(L(Q[t]))for L,Q in XZ];wt=XX[0][0]*XX[1][0]*XX[2][0];assert wt;M0.append((wt,tuple(tuple(Z0)for _,Z0 in XX)))
        if not mix:assert all(canonical(*a)==canonical(*b)for a,b in zip(M0,D['normalized_final'],strict=True))
        stem=Path(D['archive']).name.removesuffix('.txt.gz')+f'-gamma{"first"if early else "late"}'+('-rebase' if mix else '')
        raw_rec=verify(S,M0,stem,M);Fp=[pack(G,O)[0]for _,G,O,_ in choices];file=stem+'-live-tape.json.gz'
        C=dict(FMM_linear_tape_format=1,shape=S,rank=rank,linear=sum(a[0]for a in choices),masks=[sorted(z)for z in M],phases=Fp,source_archive=raw_rec['archive'],source_archive_uncompressed_sha256=raw_rec['sha256_uncompressed'])
        with gzip.GzipFile(filename=file,mode='wb',mtime=0,compresslevel=3)as z:z.write(json.dumps(C,separators=(',',':')).encode())
        source_audit(file);adjoint(file);rev=file.removesuffix('.json.gz')+'-lane-adjoint.json.gz';reverse_audit(rev);X=json.load(gzip.open(rev,'rt'))
        run0.append(dict(gamma_first=early,receivers_rebased=mix,rank=rank,linear=X['linear'],counts=X['counts'],tape=rev,source=raw_rec))
        print(run0[-1],flush=True)
    file=Path(D['archive']).name.removesuffix('.txt.gz')+'-GAMMA-FACTORED-ARITHMETIC.json'
    Path(file).write_text(json.dumps(dict(shape=S,s=s,source=D['archive'],candidates=run0,seconds=time.monotonic()-t0,scope='same literal masks and rank, three transfer schedules independent exact replay of every factor and complete Brent'),indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
