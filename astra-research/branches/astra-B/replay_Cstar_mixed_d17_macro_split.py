"""Rebuild all four exact macro split leaves and replay the identical holes."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from pathlib import Path
import gzip,json,hashlib
import materialize_B_E35_76_nested_public_leaves as B
from materialize_E35_Cstar_cap96_nested import incomp,frompublic,open_source,ORLY
from install_E51_column_aggregate import normalize,norm
from E35_odd_triangle_star_potential_materialize import verify
from compare_Cstar_mixed_half_macro_splits import plan,L
from verify_even_star_large_ordinary import run as verify_many
ROOT=Path.cwd().parents[2]

def public_local(path,expected):
    A=path.read_bytes();sha=hashlib.sha256(A).hexdigest()
    q=dict(file=str(path),sha256=sha,provider='local-pinned',url=str(path))
    (S,r,f),J=frompublic(q);assert r==expected
    return (S,r,f),J

def grouped(Z,R63,R123):
    S,T=Z;assert S==(2,5,6)
    W=(4,7,3);D=tuple(s*w for s,w in zip(S,W));assert D==(8,35,18)
    group=[(2,41),(3,45),(4,11),(31,43)];old={i for U in group for i in U};group.extend((i,)for i in range(len(T))if i not in old)
    assert B.cert(S,T)==3600
    H=[];summary=[]
    for G in group:
        A,_=norm(T[G[0]][1][0]);V=[]
        for i in G:
            w,Z0=T[i];X,c=norm(Z0[0]);assert X==A
            V.append((w*c,Z0[1],Z0[2]))
        K=(4,7,3*len(G));_,Q=B.orient(B.raw(R63 if len(G)==1 else R123),K);before=len(H)
        def scatter(l,h):
            k=(l+1)%3;x,y=divmod(h,K[k])
            if l==0:
                return ((((i//S[1])*W[0]+x)*D[1]+(i%S[1])*W[1]+y,a)for i,a in A)
            if l==1:
                g,j=divmod(y,W[2]);X=V[g][1]
                return ((((i//S[2])*W[1]+x)*D[2]+(i%S[2])*W[2]+j,a)for i,a in X)
            g,j=divmod(x,W[2]);w,B0,X=V[g]
            return ((((i//S[0])*W[2]+j)*D[0]+(i%S[0])*W[0]+y,w*a)for i,a in X)
        for w,Q0 in Q:
            A0=[]
            for l,O in enumerate(Q0):
                t=defaultdict(F)
                for i,c in O:
                    for j,v in scatter(l,i):t[j]+=c*v
                k,R=normalize(t);assert k;w*=k;A0.append(tuple(R))
            H.append((w,tuple(A0)))
        assert len(H)-before==len(Q)
        summary.append(dict(group=G,rank=len(Q),inner=K))
    assert len(H)==2949
    J=B.emit(D,H,'CSTAR-MIXED-d17-grouped-macro-R2949');J.update(groups=summary)
    verify_many([J['archive']]);return J

def run():
    cat3='known/section7/3x4x7-r63-dumas_pernet_sedoglavic_2025-ac0e1ad.json'
    A=B.emit(*B.cat(cat3),'CSTAR-MIXED-d17-DPS63');
    if not Path(A['archive'].removesuffix('.txt.gz')+'.verify.log').is_file():verify_many([A['archive']]);
    L0={(3,4,7):(63,A['archive'])}
    R0,X=public_local(ROOT/'.local/ref/FastMatrixMultiplication/schemes/known/alpha_evolve/4x4x7_m85_mod0.json',85)
    R1,Y=public_local(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results/ZT/4x6x7_m123_ZT.json',123)
    L0[(4,4,7)]=(R0[1],R0[2])
    title='known/section6/2x5x6-r47-perminov_cr181_fv63_cn332_ZT_reduced-413a41d.json'
    T=B.orient(B.cat(title),(2,6,5))
    P=incomp(*T,((4,4),(3,3,3,4,3,3),(7,7,7,7,7)),L0,3181,'MIXED-d17-ordinary-macro-R3181')
    assert P and P['rank']==3181
    title1='bud-bases/section6/2x5x6-r47-perminov_serbase_Z-5962adf.json'
    W=grouped(B.orient(B.cat(title1),(2,5,6)),A['archive'],R1[2]);assert W['rank']==2949
    url=f'https://raw.githubusercontent.com/avivorly/matmul-explicit-schemes/{ORLY}/r15/8x19x26-r2389.json';q='8x19x26-r2389-CSTAR-d17-macro-Orly.json'
    Q,sha=open_source(q,url)
    z,c=frompublic(dict(file=q,sha256=sha,provider='Orly-CSTAR-d17',url=url));assert z[1]==2389
    import E35_odd_successive_defect_completions as E0
    E0.HERE=Path.cwd();f0=Path('26x27x27_m8816_Q_odd_LITA_successive_defect_fill.txt.gz')
    if not f0.is_file():E0.run(27,(0,),improved=True,fresh_gamma=True)
    assert f0.is_file();verify_many([f0])
    S=(34,35,35);d,m,h=17,8,1;r,parts,_,_=plan(d,m,h);assert r==17335
    leaves={(8,19,35):P['archive'],(8,19,26):z[2],(8,18,35):W['archive'],(26,27,27):f0}
    widths=tuple((range(m),range(m,2*m),range(2*m,n))for n in S);T=[];D=[]
    Mn=[{i*S[(j+1)%3]+k for i in range(m)for k in (range(2*m)if j<h else range(m,2*m))}for j in range(3)]
    for Q,K in parts:
        X=[tuple(i for j in q for i in widths[k][j])for k,q in enumerate(Q)];r0=len(T)
        assert tuple(map(len,X))==K
        a=tuple(sorted(K));path=leaves[a];_,U=B.orient(B.raw(path),K)
        assert len(U)==L[a]
        for w,V in U:
            H=[]
            for j,F0 in enumerate(V):
                k=(j+1)%3;v=tuple((X[j][i//K[k]]*S[k]+X[k][i%K[k]],c)for i,c in F0)
                assert not any(i in Mn[j]for i,c in v);H.append(tuple(sorted(v)))
            T.append((w,tuple(H)))
        D.append(dict(dims=K,axis_categories=Q,rank=len(T)-r0,archive=str(path)))
    assert len(T)==r
    stem='34x35x35_m17335_Q_B-E35-MIXED-HALF1-d17-EXACT-MACRO-SPLIT'
    P0=verify(S,T,stem,Mn)
    J=dict(shape=S,rank=r,components=D,physical=P0,all_matched_holes=[sorted(D)for D in Mn],contender='34x35x35_m17240_Q_B-E35-MIXED-HALF-NONLOCAL-m8-a1-h1-LITA-inner-certificate.json',scope='same mask bit-for-bit, exact physically replayed four-box cheapest macro partition and contender; no unmasked claim')
    P1=json.loads(Path(J['contender']).read_bytes());assert P1['archive']['verification']['violations']==0
    Path(stem+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k!='all_matched_holes'},flush=True)
if __name__=='__main__':run()
