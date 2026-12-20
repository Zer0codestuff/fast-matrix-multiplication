"""Exact shared structured E35 DAG through a tagged unimodular output-band projection."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import gzip,sys,json,time,subprocess,hashlib
from e12_circuit import Tape
from evaluate_mod_fmm import live
from complete_fmm_crop import rows
from install_E51_column_aggregate import load,read,normalize,write
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,drops
from materialize_band_hole_rankone import basis
HERE=Path(__file__).resolve().parent

def substitute(S,O,K,coords):
    T=Tape(K);V=[T.zero,*[sum((T.atom(i)*v for i,v in W),T.zero)for W in coords]]
    assert len(V)==S.n+1
    def a(i):return V[i]if i>=0 else -V[-i]
    for k,i,j in S.code[S.n+1:]:V.append(a(i)+a(j)if k=='A'else a(i)*j)
    return T,[a(u).x for u in O]
def substitute_axis_factored(S,O,K0,K1,H,A,masks,order,gamma_shift=None):
    """Same masked Kronecker pullback, exposing one-axis sums before the other."""
    from functools import cache
    T=Tape(K0*K1)
    def physical(i,j):
        q=i*K1+j
        return T.zero if q in masks else T.atom(q)
    @cache
    def left(x,j):
        return sum((physical(i,j)*u for i,u in H[x]),T.zero)
    @cache
    def right(i,y):
        return sum((physical(i,j)*v for j,v in A[y]),T.zero)
    if order=='left':
        V=[T.zero,*[sum((left(x,j)*v for j,v in A[y]),T.zero)for x in range(K0)for y in range(K1)]]
    else:
        assert order=='right'
        V=[T.zero,*[sum((right(i,y)*u for i,u in H[x]),T.zero)for x in range(K0)for y in range(K1)]]
    if gamma_shift is not None:V.append(sum((T.atom(i)*v for i,v in gamma_shift),T.zero))
    assert len(V)==S.n+1
    def a(i):return V[i]if i>=0 else -V[-i]
    for k,i,j in S.code[S.n+1:]:V.append(a(i)+a(j)if k=='A'else a(i)*j)
    return T,[a(u).x for u in O]
def run(name):
    t0=time.monotonic();pa=Path(name);J=json.loads(pa.with_name(pa.name.removesuffix('.txt.gz')+'-certificate.json').read_text())
    perm=tuple(J['axis_perm_to_source']);a,b,c=shape=tuple(J['shape']);d=b//2;n=2*d+1;t=d-2
    assert shape==(n,2*d,2*d)
    missing=set(J['omitted_source_terms']);cols=set(J['absent_columns']);row=J['absent_rows'][0]
    L=[list(map(F,R))for R in J['L']];R=[list(map(F,R))for R in J['R']]
    X=J['rank_one_row_vector'];Y=[[(i,F(v))for i,v in W]for W in J['column_span']]
    L0,Linv,dL=basis(a,(row,),(X,))
    R0,Rinv,dR=basis(c,sorted(cols)[:len(Y)],Y)
    assert L==L0 and R==R0
    def sp(U):return [tuple((j,v)for j,v in enumerate(W)if v)for W in U]
    S=(sp(L),sp([[int(i==j)for j in range(b)]for i in range(b)]),sp(zip(*Rinv)))
    V=(S[1],sp(R),sp(zip(*Linv)))
    M=(2*d,2*d,n);P,Q=rebase(n);Fill,M0=explicit_completion(n,(0,1));assert M==tuple(M0);dead=drops(d,(0,1),True)
    N=J['source_rank'];methods=[]
    with gzip.open(pa,'rt')as f:h,r=load(f);U=tuple(read(l)for l in f)
    assert h==shape and len(U)==r
    for branch in [(True,True,True),(True,True,False),(True,False,False)]:
        T=[];O=[];R2=[];projs=[]
        for k in range(3):
            kj=(k+1)%3;ax=perm[k];ay=perm[kj];trans=ay!=(ax+1)%3;ax0=ay if trans else ax;ay0=ax if trans else ay
            assert ay0==(ax0+1)%3
            Src,out=build_map(n,ax0,M,Fill,P,Q,branch[0],True,dead,tuned=branch[1],fused=branch[2])
            assert len(out)==N
            coords=[]
            for h in range(M[ax0]*M[ay0]):
                i,j=divmod(h,M[ay0])
                if trans:i,j=j,i
                V0=tuple((u*shape[kj]+v,x*y)for u,x in S[k][i]for v,y in V[k][j]if not(k==2 and v==row and u in cols))
                coords.append(V0)
            Tp,Or=substitute(Src,out,shape[k]*shape[kj],coords)
            T.append(Tp);O.append(Or);R2.append(rows(Tp));projs.append((ax0,trans))
        count=0;indices=[];bad=[];candidate=[]
        for j,W in enumerate(zip(*O,strict=True)):
            Z=[normalize(R2[i](v))for i,v in enumerate(W)]
            nonzero=all(a0 for a0,b0 in Z);assert nonzero==(j not in missing),(j,nonzero)
            if not nonzero:continue
            w,G=U[count]
            b0=[tuple(X)==Y for (u,X),Y in zip(Z,G,strict=True)]
            ratio=Z[0][0]*Z[1][0]*Z[2][0]/w/(1 if branch[1] else t**3)
            if not all(b0)or ratio!=1:bad.append((j,b0,str(ratio)))
            count+=1;indices.append(j)
            candidate.append((Z[0][0]*Z[1][0]*Z[2][0]/(1 if branch[1] else t**3),[Z[i][1]for i in range(3)]))
        assert count==r
        altered=None;verification=None
        if bad:
            altered=pa.with_name(pa.name.removesuffix('.txt.gz')+f'-structured-{int(branch[2])}.txt.gz')
            with gzip.GzipFile(filename=str(altered),mode='wb',mtime=0,compresslevel=3)as z:
                z.write(f'FMMQ1 {a} {b} {c} {r}\n'.encode())
                for w,G in candidate:write(z,w,G)
            cli=['./verify_corner_multi_FMMQ.run',str(altered),'2',str(row),'0',','.join(map(str,sorted(cols)))]
            S0=subprocess.run(cli,check=False,text=True,capture_output=True)
            if S0.returncode!=0:
                print('rejected alternate coefficient gauge',branch,S0.stderr,flush=True);continue
            verification=json.loads(S0.stdout)
            assert verification['rank']==r and verification['violations']==0
            altered.with_name(altered.name.removesuffix('.txt.gz')+'.verify.log').write_text(S0.stdout)
            altered=dict(archive=altered.name,uncompressed_sha256=hashlib.sha256(gzip.open(altered,'rb').read()).hexdigest())
        L1=[live(T[k],[O[k][i]for i in indices])for k in range(3)]
        reached=sum(0<i<=T[2].n for i in L1[2][0]);C0=[dict(z)for _,z in L1];adj=r-reached
        methods.append(dict(steiner=branch[0],fused=branch[2],tuned=branch[1],direct=C0,output_inputs_reached=reached,transposition_adjustment=adj,linear=sum(sum(Z.values())for Z in C0)+adj+(0 if branch[1] else reached),output_unscale=0 if branch[1] else reached,verified_active_rank_one=count if not bad else None,alternate=altered,exact_masked_verification=verification))
    result=dict(shape=shape,rank=r,linear_upper=min(Z['linear']for Z in methods),models=methods,source=pa.name,rotation=perm,elapsed=time.monotonic()-t0,scope='one rank product plus separately counted additions/subtractions and nonunit constants; signs/copies free; same projected tensor (exact per-rank matching or complete masked Brent replay)')
    out=pa.with_name(pa.name.removesuffix('.txt.gz')+'-structured-cost.json');out.write_text(json.dumps(result,indent=2)+'\n');print(result,flush=True)
if __name__=='__main__':run(sys.argv[1])
