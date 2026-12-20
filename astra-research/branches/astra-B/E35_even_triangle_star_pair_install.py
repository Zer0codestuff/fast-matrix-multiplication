"""Install the uniform 8+3 even face–edge identity on two paired star masks."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict,Counter
from fractions import Fraction as F
from math import comb
import json,sys,time
from sympy import eye,Matrix,Rational
from E35_even_triangle_star_joint_price import choose
from E35_even_star_tradeoff import geometry
from E35_even_Ferrers_star_flags import basis
from E35_even_gauge_control_materialize import transfer,basis as rectangular_basis
from E35_three_defect_triple_star_masks import archival
from compile_E35_odd_steiner import ROOT,construct
from audit_even_LITA_star_extra_tags import tags
from scout_projected_noncommon_pair_kernels import pair
from E35_masked_pair_gram_probe import apply

def run(d,s,path,wide=None,rev=False,inside=False):
    n=2*d;I=eye(n);t0=time.monotonic();note=None;c_only="--c-only" in sys.argv
    if wide:
        note=choose(d,*wide);assert note
        s=note['s'];u,v,b=note['u'],note['v'],note['boundaries'];ka=note['thin_stars'];kc=note['fat_stars'];PA,thin=geometry(d,ka,wide[1],note['thin_plan']);U=[thin[j,:].T for j in range(thin.rows)]
        mu=sum((I[:,j]-I[:,d+j]for j in range(d)),Matrix.zeros(n,1))*Rational(1,2*(d-2));C=[I[:,j]-I[:,0]for j in range(1,u+1)]
        if b==1:C.append(mu-I[:,0])
        elif b==2:C.extend((mu-I[:,0],mu+I[:,0]))
        V0=tuple(range(1,v+1))if v<d else (*range(1,d),0);C.extend(I[:,0]-I[:,d+j]for j in V0);F0=[U,[],C];kk=(ka,0,kc)
    elif not inside:
        U=[I[:,j]-I[:,0]for j in range(1,s+1)];V=[I[:,0]-I[:,d+j]for j in range(1,s+1)];F0=[[] if c_only else U,[],[*U,*V]];kk=(0 if c_only else s,0,s)
    A0=range(1,s+1) if s<d else range(d);assert 3<=s<=d and (s<d or inside)
    if not inside:
        GG=[basis(d,k,F0[i-1])for i,k in enumerate(kk)];M=[{i*n+j for i,j in product(range(k),range(len(W)))}for k,W in zip(kk,F0,strict=True)];
    if inside:
        assert not wide and not rev and not c_only
        V0=list(A0);a0=V0[0];U=[I[:,j]-I[:,a0]for j in V0 if j!=a0];V=[I[:,a0]-I[:,d+j]for j in V0];R=Matrix.vstack(*[(I[:,j]+I[:,d+j]).T for j in V0]);Z0=Matrix.zeros(0,n)
        r0=set(range(s));c0=set(range(s-1))|set(range(s,2*s));c1=set(range(s-1));
        GG=[rectangular_basis(R,Matrix.hstack(*U,*V).T,r0,c0),rectangular_basis(Z0,Matrix.hstack(*U).T,set(),c1),rectangular_basis(R,Z0,r0,set())]
        M=[{i*n+j for i,j in product(r0,c1)},set(),{i*n+j for i,j in product(r0,c0)}]
    if rev:
        GG=[G[:,::-1]for G in GG];M=[{n*n-1-i for i in V}for V in M]

    J,T=transfer(Path(path),GG,M,mapped=True,skip_compression=True);print('projected',len(T),J['phase_omissions'],time.monotonic()-t0,flush=True)
    W=tuple(tags(d));K={W[j]:i for i,j in enumerate(J['source_index'])};U=construct.read_lita(ROOT/'.local/ref/lita.py');U._check_dimension=lambda n:None;D=U._Lift(n);Z={tag:V for tag,V in zip(W,(*U._triangles(D),*U._ordinary_edges(D)))};G,H=[[[tuple((i,F(v))for i,v in enumerate(R)if v)for R in M.tolist()]for M in X]for X in [GG,[a.inv().T for a in GG]]];Scale={};A={};check=0;lt=[];face=[]
    def sh(tag):
        if tag in Scale:return Scale[tag]
        if tag not in K:
            Scale[tag]=None;return None
        i=K[tag];raw=Z[tag];P=[]
        for h in (0,2):
            X=raw[h];Y0=defaultdict(F);q=(h+1)%3
            for u,z in X.numerators.items():
                x,y=divmod(u,n);c=F(z,X.denominator)
                for (a,v),(b,w)in product(G[h][x],H[q][y]):
                    if a*n+b not in M[h]:Y0[a*n+b]+=c*v*w
            Z0={j:x for j,x in Y0.items()if x};V=dict(T[i][1][h]);assert set(Z0)==set(V),(tag,h);j=min(V);k=Z0[j]/V[j];assert Z0=={a:k*v for a,v in V.items()};P.append(k)
        Scale[tag]=i,P[0]*P[1];A[i]=pair(T[i][1],1);return Scale[tag]
    for X in combinations(A0,3):
        for R in (X,X[::-1]):
            Q=[]
            for i in range(3):
                p=R[i:]+R[:i];Q.extend((('tri',p,b),1)for b in (0,3));
                if not i:Q.extend((('cube',p,b),-1)for b in (0,3))
                Q.extend((('edge',(p[0],p[1]),j),1)for j in ((1,6) if c_only else (1,)))
            if '--cube-pivot' in sys.argv:
                z=next(i for i,(V,_) in enumerate(Q) if V[0]=='cube')
                Q.insert(0,Q.pop(z))
            E=[]
            for tag,v in Q:
                x=sh(tag)
                if x is None:
                    assert tag[0]=='edge',tag;continue
                E.append((x[0],x[1]*v))
            B=defaultdict(F)
            for i,v in E:
                for q,w in A[i].items():B[q]+=v*w
            assert not any(B.values()),(R,[(q,v)for q,v in B.items()if v][:3]);check+=len(B)
            i,v=E[0];lt.append((i,tuple((j,-w/v)for j,w in E[1:])));face.append(dict(orientation=R,pivot=Q[0][0],relation_tags=[(g,int(v))for g,v in Q],coefficient_rows=len(B)))
    assert len(lt)==2*comb(s,3);P0={i for i,_ in lt};assert not any(P0&{j for j,_ in L}for i,L in lt);V=apply(T,1,lt);r=len(V);expected=(n**3+9*n*n+17*n+12)//3-(note['score']if note else ((6*s*(s-1)) if inside else ((4*s*s-2*s) if c_only else (6*s*s-2*s)))+2*comb(s,3));assert r<=expected
    stem=f'{n}x{n}x{n}_m{r}_Q_B-EVEN-TRIANGLE-STAR-PAIR-s{s}'+('wide-'+'x'.join(map(str,wide)) if wide else '')+('-tail'if rev else '')+('-inside'if inside else '')+('-cube-pivot'if '--cube-pivot' in sys.argv else '')+('-C-only'if c_only else '');pre=archival(n,T,stem+'-before-pair',M) if '--baseline' in sys.argv else None;D0=archival(n,V,stem,M);D0=dict(shape=[n]*3,rank=r,raw_unmasked=J['raw']+J['union'],before_pair=len(T),baseline=pre,pair_relations=[(i,[(j,str(v))for j,v in W])for i,W in lt],after_pair=r,expected=expected,cutset=list(A0),ref=A0[0] if inside else 0,wide_plan=note,source=str(path),physical=D0,triangle_pivot_count=len(lt),pair_coefficients_checked=check,orientations=face,A_holes=sorted(M[0]),B_holes=sorted(M[1]),C_holes=sorted(M[2]),gauge=[[[str(t)for t in V]for V in W.tolist()]for W in GG],seconds=time.monotonic()-t0);Path(stem+'-certificate.json').write_text(json.dumps(D0,indent=2)+'\n');print({k:v for k,v in D0.items()if k not in ('A_holes','B_holes','C_holes','gauge','orientations')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],next((tuple(map(int,x.split(',')))for x in sys.argv[4:]if not x.startswith('--')),None),'--tail' in sys.argv,'--inside' in sys.argv)
