"""Reproduce the exact four-box macro control against 32x33x33/14031."""
from pathlib import Path
import json
from fractions import Fraction as F
import materialize_B_E35_76_nested_public_leaves as B
from materialize_E35_Cstar_cap96_nested import incomp,frompublic,open_source,ORLY
from replay_Cstar_mixed_d17_macro_split import public_local
from compare_Cstar_opposite_half_macro_splits import plan,L
from verify_even_star_large_ordinary import run as verify_many
from E35_odd_triangle_star_potential_materialize import verify

from itertools import accumulate,product
from collections import defaultdict
from install_E51_column_aggregate import normalize
from materialize_E35_Cstar_cap96_nested import outer_cost
def incomp_actual(S,T,W,leaves,rank,label,quiet=False):
    a=outer_cost(S,T,W,leaves)
    if not a or a[0]!=rank:return None
    eq=B.cert(S,T);D=tuple(map(sum,W));cached=None
    if cached:
        leaves[tuple(sorted(D))]=(rank,cached['archive']);return cached
    pr=tuple(tuple(accumulate((0,*x)))for x in W);V=[];L=[]
    for j,((w,G),(r,K,path)) in enumerate(zip(T,a[1],strict=True)):
        S0,U=B.orient(B.raw(path),K);assert S0==K and len(U)==r
        TT=[]
        for k,Z in enumerate(G):
            n=(k+1)%3;s=S[n];AA=[(h//s,h%s,c)for h,c in Z]
            TT.append([tuple(((pr[k][a]+x)*D[n]+pr[n][b]+y,c)for a,b,c in AA if x<W[k][a]and y<W[n][b])for x,y in product(range(K[k]),range(K[n]))])
        p0=len(V)
        for t,H0 in U:
            wt=w*t;Y=[]
            for Z,slot in zip(H0,TT,strict=True):
                C=defaultdict(F)
                for i,u in Z:
                    for h,v in slot[i]:C[h]+=u*v
                z,X=normalize(C)
                if not z:break
                wt*=z;Y.append(tuple(X))
            if len(Y)==3:V.append((wt,tuple(Y)))
        L.append(dict(id=j,shape=K,nominal=r,live=len(V)-p0,source=path))
    assert len(V)<=rank
    Y=B.emit(D,V,'CSTAR-CAP96-'+label);Y.update(basis_outer_exact=eq,nominal_rank=rank,leaves=L,widths=W);verify_many([Y['archive']])
    if not quiet:print('nested',D,rank,Y['archive'],flush=True)
    leaves[tuple(sorted(D))]=(len(V),Y['archive']);return Y

def run():
    root=Path.cwd().parents[2];all_leaves={};provenance=[]
    sources={40:'known/section5/2x5x5-r40-perminov_ZT-8aea8c8.json',47:'known/section6/2x5x6-r47-perminov_cr181_fv63_cn332_ZT_reduced-413a41d.json',56:'known/section6/2x6x6-r56-stapleton_2026-d9ff268.json'}
    for K,r in zip(((2,5,5),(2,5,6),(2,6,6)),(40,47,56),strict=True):
        p=B.emit(*B.orient(B.cat(sources[r]),K),f'OPPOSITE-d16-MACRO-leaf{r}')
        verify_many([p['archive']]);all_leaves[K]=r,p['archive'];provenance.append(p)
    for K,r in (((8,12,16),956),((9,12,16),1035),((8,12,17),1018),((9,12,17),1120)):
        s='x'.join(map(str,K))
        if K[-1]==16:
            k,p=public_local(root/f'.local/ref/FastMatrixMultiplication/schemes/results/Q/{s}_m{r}_Q.json',r)
        else:
            url=f'https://raw.githubusercontent.com/avivorly/matmul-explicit-schemes/{ORLY}/r18/{s}-r{r}.json'
            s0=f'{s}-r{r}-OPPOSITE-d16-MACRO-Orly.json';_,sha=open_source(s0,url)
            k,p=frompublic(dict(file=s0,url=url,sha256=sha,provider='Orly-OPPOSITE-d16-MACRO'))
        assert k[1]==r;all_leaves[K]=r,k[2];provenance.append(p)
    for K in ((8,17,33),(17,24,33)):
        s='x'.join(map(str,K));q,=json.loads(Path(f'B-F05-TARGETED-ORDINARY-{s}.json').read_bytes());R=q['rank'];O=B.cat(q['source']['file']);o=tuple(q['source']['orientation']);p0=tuple(O[0][k]for k in o);assert p0==tuple(q['source']['shape'])
        p=incomp_actual(*B.orient(O,p0),q['widths'],all_leaves,R,'OPPOSITE-d16-MACRO-R'+str(R));assert p and p['rank']<=R;all_leaves[K]=p['rank'],p['archive'];provenance.append(p)
    A=Path('../astra-E/16x16x16_m2228_Q_even_F07S-inner-LITA.txt.gz');B0=Path('../astra-E/16x16x17_m2385_Q_odd_LITA_successive_defect_fill.txt.gz')
    assert all(x.is_file()for x in (A,B0))
    all_leaves[16,16,16]=2228,str(A);all_leaves[16,16,17]=2385,str(B0)
    import subprocess
    for X in (A,B0):
        U=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',str(X)],text=True);V=json.loads(U);assert V['violations']==0
        Path(X.name.removesuffix('.txt.gz')+'.opposite-macro-independent.verify.log').write_text(U)
    S=(32,33,33);d,m=16,8;rank,parts=plan(d,m,False);assert rank==14634
    rows=(range(0,m),range(m,2*m),range(2*m,S[0]));j=(range(2*m),range(2*m,S[1]));k=(range(2*m),range(2*m,S[2]));W=(rows,j,k)
    M=[{a*S[1]+b for a in range(m)for b in range(2*m)},set(),{a*S[0]+b for a in range(2*m)for b in range(m,2*m)}]
    out=[];P=[]
    for Q,H in parts:
        X=[tuple(i for h in V for i in W[k][h])for k,V in enumerate(Q)]
        assert tuple(map(len,X))==H
        z=tuple(sorted(H));c,f=all_leaves[z];_,U=B.orient(B.raw(f),H)
        assert len(U)==c<=L[z]
        for w,Z in U:
            R=[]
            for j,V in enumerate(Z):
                k=(j+1)%3;I=tuple(sorted((X[j][i//H[k]]*S[k]+X[k][i%H[k]],c)for i,c in V))
                assert not any(i in M[j] for i,c in I);R.append(I)
            out.append((w,tuple(R)))
        P.append(dict(shape=H,rank=c,macro_category=Q,source=f))
    assert len(out)<=rank;nominal,rank=rank,len(out)
    s=f'32x33x33_m{rank}_Q_B-E35-OPPOSITE-HALF-d16-EXACT-MACRO-SPLIT'
    R=verify(S,out,s,M)
    J=dict(shape=S,rank=rank,nominal_rank=nominal,parts=P,provenance=provenance,physical=R,masks=[sorted(A)for A in M],contender='32x33x33_m14031_Q_B-E35-OPPOSITE-HALF-ZERO-CORE-NONLOCAL-m8-a1-certificate.json',scope='same literal masks; exact cheapest candidate within the pinned 23 macro rectangles; not unrestricted masked optimality')
    assert json.load(open(J['contender']))['archive']['verification']['violations']==0
    Path(s+'-certificate.json').write_text(json.dumps(J,indent=2,default=str)+'\n');print({k:v for k,v in J.items()if k not in ('provenance','masks')},flush=True)
if __name__=='__main__':run()
