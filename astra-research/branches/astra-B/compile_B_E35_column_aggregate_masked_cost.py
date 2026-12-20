"""Matched structured arithmetic to assess gauges on the same one-defect masked tensor."""
from pathlib import Path
from fractions import Fraction as F
import gzip,sys,json,time,subprocess,hashlib
from itertools import product
from collections import defaultdict
from e12_circuit import N
from sympy import Matrix
from complete_fmm_crop import rows
from install_E51_column_aggregate import normalize,write
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,drops
from compile_E35_punctured_band_cost import substitute,substitute_axis_factored
from evaluate_mod_fmm import live
from exact_linear_tape_quotient import quotient
HERE=Path(__file__).resolve().parent

def array(A):
    return [tuple((i,F(v))for i,v in enumerate(R)if v)for R in A]
def pack_tape(T,O,V):
    Z=[]
    for i in sorted(j for j in V if j>T.n):
        op,p,q=T.code[i];Z.append((i,op,p,str(q)if op=='S'else q))
    return dict(n=T.n,outputs=O,gates=Z)

def run(name,agg,use_quotient=False,use_separable=False,export_tape=False,merge2=False):
    t0=time.monotonic();f=Path(name);J=json.loads(f.read_text());a,b,c=K=tuple(J['shape']);assert a+1==b==c
    d=a//2;n=b;source=J['source_rank']
    masks=[frozenset(J.get(k+'_holes',[]))for k in 'ABC'];assert any(masks)
    root=f.name.removesuffix('-certificate.json')+'-column-aggregate-structured'+('-quotient' if use_quotient else '')+('-separable' if use_separable else '')+('-merge2' if merge2 else '');results=[]
    expected=J['rank'];P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));assert tuple(S)==K
    gamma=J.get('chosen_gamma_shifts');d0=drops(d,(0,),True,gamma is not None)
    if gamma is not None:
        assert not agg;gamma=[tuple((i,F(v))for i,v in L)for L in gamma];source=J['formal_source_rank']
    R=[[build_map(n,k,S,Fill,P,Q,True,True,d0,tuned=True,fused=v,column_aggregates=agg,free_gamma=gamma is not None)for v in (False,True)]for k in range(3)]
    def inv(X):return [[F(str(z))for z in R]for R in zip(*Matrix(X).inv().tolist())]
    for mode in ('structured_gauge',):
        I=[[[F(i==j)for j in range(k)]for i in range(k)]for k in K]
        if mode=='structured_gauge':
            G=[J['short_basis_G0'],J.get('inner_basis',J.get('inner_basis_G1',I[1])),J['long_basis_G2']]
            G=[[[F(v)for v in R]for R in X]for X in G]
        else:G=I
        H=[array(W)for W in G];A=[array(inv(W))for W in G]
        C=[]
        for k,Q0 in enumerate(R):
            v=(k+1)%3;Z=[]
            for x,y in product(range(K[k]),range(K[v])):
                Z.append(tuple((i*K[v]+j,u*w)for i,u in H[k][x]for j,w in A[v][y]if i*K[v]+j not in masks[k]))
            if gamma is not None:
                assert all(i not in masks[k]for i,v in gamma[k]);Z.append(gamma[k])
            Q1=[]
            for fused,(A0,O0) in enumerate(Q0):
                assert len(O0)==source
                for order in (('flat','left','right')if use_separable else ('flat',)):
                    S0,S1=substitute(A0,O0,K[k]*K[v],Z)if order=='flat'else substitute_axis_factored(A0,O0,K[k],K[v],H[k],A[v],masks[k],order,None if gamma is None else gamma[k])
                    L0=rows(S0);D=[L0(v)if v else {} for v in S1];Q1.append((S0,S1,D,bool(fused),order))
            assert all(q[2]==Q1[0][2]for q in Q1),f'Fused/axis factored form mismatch phase {k}'
            C.append(Q1)
        keep=[];sequence=[]
        for i,G0 in enumerate(zip(*(Q0[0][2]for Q0 in C),strict=True)):
            if not all(G0):continue
            scalars,Vs=zip(*(normalize(X)for X in G0),strict=True);w=scalars[0]*scalars[1]*scalars[2]
            sequence.append((w,Vs));keep.append(i)
        merge_recipe=[]
        if merge2:
            for k in range(3):
                b0,c0=(k+1)%3,(k+2)%3; groups=defaultdict(list)
                for i in keep:
                    p0,p1=normalize(C[b0][0][2][i]),normalize(C[c0][0][2][i]);groups[tuple(p0[1]),tuple(p1[1])].append((i,p0[0]*p1[0]))
                rm=set()
                for group in groups.values():
                    if len(group)<2:continue
                    h,z=group[0];rays=[]
                    for i,w in group[1:]:rays.append((i,F(w,z)));rm.add(i)
                    for T0,O0,D0,fused,order in C[k]:
                        O0[h]=(N(T0,O0[h])+sum(q*N(T0,O0[i])for i,q in rays)).x
                        D0[h]=rows(T0)(O0[h]);assert D0[h]
                    merge_recipe.append((k,h,[(i,str(q))for i,q in rays]))
                keep=[i for i in keep if i not in rm]
            sequence=[]
            for i in keep:
                coeff,V=zip(*(normalize(C[k][0][2][i])for k in range(3)),strict=True)
                sequence.append((coeff[0]*coeff[1]*coeff[2],V))
        rank=len(keep)
        if mode=='structured_gauge':assert rank<=expected
        doc=[];exports=[]
        for k,Q0 in enumerate(C):
            arr=[];winner=None
            for T0,O0,L0,fused,order in Q0:
                O=[O0[i]for i in keep]
                for q in (('none','signed','projective') if use_quotient else ('none',)):
                    S1,O1,M=(T0,O,{})if q=='none'else quotient(T0,O,q=='projective')
                    V,D=live(S1,O1);n0=sum(1<=x<=S1.n for x in V);adj=rank-n0 if k==2 else 0
                    score=sum(D.values())+adj
                    if winner is None or score<winner[0]:winner=(score,S1,O1,V)
                    arr.append(dict(phase=k,fused=fused,substitution_order=order,quotient=q,quotient_stats=M,additions=D.get('A',0),scalings=D.get('S',0),inputs_reached=n0,transpose=adj,linear=sum(D.values())+adj))
            doc.append(dict(min(arr,key=lambda v:v['linear']),alternatives=arr))
            if export_tape:exports.append(pack_tape(*winner[1:]))
        stem=HERE/(root+'-'+mode+'.txt.gz');h=hashlib.sha256()
        with gzip.GzipFile(filename=str(stem),mode='wb',mtime=0,compresslevel=3)as z:
            def put(q):h.update(q);z.write(q)
            put(f'FMMQ1 {a} {b} {c} {rank}\n'.encode())
            class Sink:
                def write(self,q):put(q)
            for w,G in sequence:write(Sink(),w,G)
        cmd=['./verify_staircase_FMMQ.run',str(stem),*(f'{k}:{i}'for k,V in enumerate(masks)for i in sorted(V))]
        raw=subprocess.check_output(cmd,text=True);test=json.loads(raw);assert test['rank']==rank and test['violations']==0
        stem.with_name(stem.name.removesuffix('.txt.gz')+'.verify.log').write_text(raw)
        exported=None
        if export_tape:
            dest=HERE/(root+'-'+mode+'-live-tape.json.gz')
            raw0=json.dumps(dict(FMM_linear_tape_format=1,shape=K,rank=rank,aggregate_rows=agg,source_archive=stem.name,source_archive_uncompressed_sha256=h.hexdigest(),masks=[sorted(z)for z in masks],phases=exports,linear=sum(v['linear']for v in doc),interpretation='forward A/B, rank-wise multiply, transpose native trace-C then transpose C coordinate layout'),separators=(',',':')).encode()
            with gzip.GzipFile(filename=str(dest),mode='wb',mtime=0,compresslevel=3)as z:z.write(raw0)
            exported=dict(file=dest.name,sha256_uncompressed=hashlib.sha256(raw0).hexdigest())
        results.append(dict(mode=mode,rank=rank,phases=doc,exported_live_tape=exported,linear=sum(v['linear']for v in doc),verified_exact=test,archive=stem.name,sha256_uncompressed=h.hexdigest()))
    J0=dict(aggregate_rows=agg,exact_two_fixed_leg_merges=merge_recipe,source_certificate=f.name,shape=K,results=results,scope=('with exact signed/projective coefficient CSE; ' if use_quotient else '')+('with optional separable gauge pullbacks; 'if use_separable else '')+'matched same projected tensor and per-phase minimum of coefficient-identical structured E35 DAGs with diagonal-to-synthetic column aggregates, all exact Brent coefficients; additions/subtractions plus nonunit scales, signs and copies free',seconds=time.monotonic()-t0)
    (HERE/(root+'-matched-arithmetic.json')).write_text(json.dumps(J0,indent=2)+'\n')
    print({k:v if k!='results'else [(u['mode'],u['rank'],u['linear'])for u in v]for k,v in J0.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],{int(k):tuple(map(int,v.split(',')))for a in sys.argv[2].split(';')if a for k,v in [a.split(':')]},'--quotient' in sys.argv[3:],'--separable' in sys.argv[3:],'--tape' in sys.argv[3:],'--merge2' in sys.argv[3:])
