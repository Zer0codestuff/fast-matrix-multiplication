"""Exploit proportional raw Gamma_B affine zero equations, before any face fusions."""
from pathlib import Path
from collections import defaultdict,Counter
from fractions import Fraction as F
import sys,time,json,gzip
from E35_odd_triangle_star_potential_materialize import run as produce, verify
from compile_E35_punctured_band_cost import substitute
from complete_fmm_crop import rows
from install_E51_column_aggregate import normalize
from E35_masked_pair_gram_probe import apply
from E35_masked_pair_dense_lift import verify_pair
from exact_linear_tape_quotient import quotient
from e12_circuit import N
from evaluate_mod_fmm import live
from optimize_masked_E35_tape_adjoint import pack,run as adjoint
from audit_E35_compiled_tape import run as source_audit
from audit_E35_masked_adjoint_tape_archive import run as reverse_audit
from itertools import product

def run(d,s,w,u,export_tapes=False,one_defect=False,b_rows=0):
    t0=time.monotonic();D=produce(d,s,analytic_pairs=True,c_only=True,cohort=True,cohort_width=w,b_band=u,return_tapes=True,one_defect=one_defect,b_rows=b_rows)
    S=D['shape'];M=D['physical_masks'];J=D['source'];I=D['raw_lineages'];rel=D['relations'];raw=D['potential_maps'];tag=D['raw_index'];gamma=D['gamma_coefficients'];Sys=D['gamma_sys'];B0,A0,C0=raw[1],raw[0],raw[2]
    invtag={j:g for g,j in tag.items()};roundidx={j:tag[g] for g,(j,_)in I.items()}
    fp=rel[:2*(s*(s-1)*(s-2)//6)]
    assert len(rel)-len(fp)==1
    piv={i for i,L in fp};protected=piv|{j for i,L in fp for j,_ in L}
    protect={roundidx[j]for j in protected};Z={};P=defaultdict(list);zero0=[]
    for i,(A,c,C) in enumerate(zip(A0,gamma,C0,strict=True)):
        if not (c and A and C):continue
        X=B0[i]
        if X:P[tuple((j,-v/c)for j,v in sorted(X.items()))].append(i)
        else:zero0.append(i)
    choices=[]
    rg=tuple(sorted(P.items(),key=lambda z:(-len(z[1]),len(z[0]),z[0])))
    for V,idx in rg:
        if set(idx)&protect:continue
        choices.append((V,idx))
    V,ix=choices[0];assert ix
    T,Y,n,mp=Sys;G,O=substitute(T,Y,n,[*mp,V]);X=rows(G);U0=[X(x)for x in O];delete={i for i in range(len(B0))if B0[i] and not U0[i]and A0[i] and C0[i]}
    revive={i for i in range(len(B0))if not B0[i] and U0[i] and A0[i] and C0[i]};assert delete==set(ix) and revive==set(zero0)
    # The original face pivots retain their A,C coordinates/scales. Only
    # their freely moved B rows vary. Protect them and all their receivers.
    R=[];old_to_idx={};old_index={i:j for j,i in roundidx.items()}
    for h,W in enumerate(zip(A0,U0,C0,strict=True)):
        if not all(W):continue
        if h in old_index:old_to_idx[old_index[h]]=len(R)
        Z=[normalize(a)for a in W];w0=Z[0][0]*Z[1][0]*Z[2][0]
        R.append((w0,tuple(tuple(a)for _,a in Z)))
    Q=[(old_to_idx[i],[(old_to_idx[j],v)for j,v in L])for i,L in fp];A=apply(R,1,Q);r=len(A);assert r<=J['rank']
    stem=Path(D['archive']).name.removesuffix('.txt.gz').replace(f'_m{J["rank"]}_',f'_m{r}_')+'-gamma-multipivot'
    F0=verify(S,A,stem,M)
    stats=dict(shape=S,rank=r,old_rank=J['rank'],rank_pre_faces=len(R),source=D['archive'],deleted_tags=[invtag[i]for i in ix],revived_tags=[invtag[i]for i in zero0],num_groups=len(P),group_distribution=sorted(Counter(map(len,P.values())).items()),largest_eligible=len(ix),eligible_groups=len(choices),gamma_correction=[(i,str(v))for i,v in V],physical=F0,seconds=time.monotonic()-t0,**{v+'_holes':sorted(X)for v,X in zip('ABC',M,strict=True)})
    Path(stem+'-certificate.json').write_text(json.dumps(stats,indent=2)+'\n');print({k:v for k,v in stats.items()if k not in ('A_holes','B_holes','C_holes')},flush=True)
    if not export_tapes:return
    assert not revive and r==len(R)-len(fp)
    AIdx=tuple(sorted(set(old_to_idx)-piv));assert len(AIdx)==r
    J0=list(D['tapes']);J0[1]=G,O;scale={j:v for _,(j,v) in I.items()};req=defaultdict(list)
    for i,L in fp:
        for j,c in L:req[j].append((i,c*scale[i]/scale[j]))
    Lane=[[N(G0,O0[roundidx[j]])for j in range(len(I))]for G0,O0 in J0]
    for j,L in req.items():Lane[1][j]+=sum(c*Lane[1][i]for i,c in L)
    for i,j in product(J['cutset'],repeat=2):
        if i==j:continue
        h=I.get(('edge',(i,j),1));l=I.get(('edge',(i,j),6))
        if not h or not l:continue
        a,b=h[0],l[0];assert a in AIdx and b in AIdx
        rr=rows(J0[2][0]);assert rr(Lane[2][a].x)==rr(Lane[2][b].x)
        Lane[0][a]+=Lane[0][b];Lane[1][b]-=Lane[1][a]
    W=[]
    for k,(G,_) in enumerate(J0):
        O0=tuple(Lane[k][j].x for j in AIdx);best=None
        for t in (None,False,True):
            G1,O1=(G,O0)if t is None else quotient(G,O0,t)[:2]
            U0,m=live(G1,O1);cost=sum(m.values())+(r-sum(1<=x<=G1.n for x in U0)if k==2 else 0)
            if best is None or cost<best[0]:best=cost,G1,O1
        W.append(best);print('multi gamma phase',k,best[0],time.monotonic()-t0,flush=True)
    RAW=[];U=[(rows(G1),O1)for _,G1,O1 in W]
    for j in range(r):
        Z=[normalize(G0(O0[j]))for G0,O0 in U];wt=Z[0][0]*Z[1][0]*Z[2][0];assert wt;RAW.append((wt,tuple(tuple(P)for _,P in Z)))
    stem+='-edge-rebased-circuit';F0=verify(S,RAW,stem,M);tape=stem+'-live-tape.json.gz'
    Q=dict(FMM_linear_tape_format=1,shape=S,rank=r,linear=sum(q[0]for q in W),masks=[sorted(z)for z in M],phases=[pack(G,O)[0]for _,G,O in W],source_archive=F0['archive'],source_archive_uncompressed_sha256=F0['sha256_uncompressed'])
    with gzip.GzipFile(filename=tape,mode='wb',mtime=0,compresslevel=3)as z:z.write(json.dumps(Q,separators=(',',':')).encode())
    source_audit(tape);adjoint(tape);rev=tape.removesuffix('.json.gz')+'-lane-adjoint.json.gz';reverse_audit(rev);R0=json.load(gzip.open(rev,'rt'))
    stats.update(linear=R0['linear'],counts=R0['counts'],tape=rev,physical_tape=F0,seconds=time.monotonic()-t0)
    Path(stem+'-ledger.json').write_text(json.dumps(stats,indent=2)+'\n');print({k:v for k,v in stats.items()if k not in ('A_holes','B_holes','C_holes')},flush=True)
if __name__=='__main__':
    import argparse
    P=argparse.ArgumentParser()
    for k in ('d','s','w','u'):P.add_argument(k,type=int)
    P.add_argument('--tapes',action='store_true');P.add_argument('--one-defect',action='store_true');P.add_argument('--b-rows',type=int,default=0);q=P.parse_args()
    run(q.d,q.s,q.w,q.u,q.tapes,q.one_defect,q.b_rows)
