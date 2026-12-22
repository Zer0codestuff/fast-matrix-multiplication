"""Connect tangent geometry to exact affine matrix pencil transfers across all output rays."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json,sys
import sympy as sp
import fmm_a1237_portal_native_shears as m
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1279_singular_endpoint_target_deficit import dirs
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1296_global_ray_circuit_rankone_transfer import groups
from fmm_a1297_global_ray_circuit_ranktwo_transfer import matrix,rows,cols,rank
from fmm_a1245_portal_jet_rank_cleanup import matrix_decomp
def changes(S,G,h,X):
    assert not any((k%108)//36==h for k in X)
    U=co.defaultdict(lambda:[{}, {}, {}])
    for k,v in X.items():
        i,j=divmod(k,108);a,b=divmod(j,36);U[i][a][b]=v
    a,b=(h+1)%3,(h+2)%3;Z={}
    for l,E in enumerate(G):
        A={};k=min(E['ray'])
        for i in E['i']:
            if i not in U:continue
            F=S[i];W=U[i];s=F[h][k]
            m.add(A,outer(W[a],F[b]),s)
            m.add(A,outer(F[a],W[b]),s)
        if A:Z[l]=A
    return Z
def getvals(M,A):
    r0=rank(M);rg=r0;H=M;T=0
    q=rank(A)
    for t in range(1,q+2):
        N=M.copy();m.add(N,A,t)
        r=rank(N)
        if r>rg:rg=r;H=N;T=t
    # Degree of any minor <= rank(A). r_gen is attained at one of q+1 distinct samples.
    I=list(pivots(cols(H).values()));J=list(pivots(rows({k:v for k,v in H.items()if k//36 in I}).values()))
    assert len(I)==len(J)==rg
    if not I:return [],rg
    t=sp.symbols('t')
    D=sp.Poly(sp.Matrix([[sp.Rational(M.get(36*i+j,0))+t*sp.Rational(A.get(36*i+j,0))for j in J]for i in I]).det(),t,domain=sp.QQ)
    assert not D.is_zero and D.degree()<=q
    roots=[Q(a)for a in sp.ground_roots(D,t)if a]
    # Exact critical ranks, no need to test points where this minor remains nonzero.
    values={}
    for a in roots:
        N=M.copy();m.add(N,A,a);r=rank(N)
        if r<rg:values[a]=r
    return values,rg
def evaluate(S,G,M,delta,h,t):
    T=[];a,b=(h+1)%3,(h+2)%3
    for i,E in enumerate(G):
        if i not in delta:T.extend(S[j]for j in E['i']);continue
        N=M[i].copy();m.add(N,delta[i],t)
        for U,V in matrix_decomp(rows(N)):
            F=[{}, {}, {}];F[h]=E['ray'];F[a]=U;F[b]=V;T.append(F)
    m.brent(T)
    return T
def check(S,G,M,delta,h,meta,C):
    P={};baseline=0
    for i,A in delta.items():
        vals,r=getvals(M[i],A);P[i]=(vals,r);baseline+=r-len(G[i]['i'])
    V=set().union(*(L.keys()for L,r in P.values()))
    C['families']+=1
    C['critical_points']+=len(V)
    for t in sorted(V):
        d=baseline+sum(L.get(t,r)-r for L,r in P.values())
        C['best_delta']=min(C.get('best_delta',0),d)
        if d<0:
            T=evaluate(S,G,M,delta,h,t);assert len(T)==len(S)+d
            info=dict(meta,t=str(t),bank=h,terms=len(T))
            m.dump_tape(f'A1236/affine-ray-pencil-{meta["seed"]}-{h}-{meta["id"]}-exact-{len(T)}-{str(t).replace("/","_")}.json',T,info.copy())
            print('exact',info,flush=True)
            if len(T)<=152:raise SystemExit('verified 152 or below')
    return sum(bool(L)for L,r in P.values()),baseline
def main():
    H0=json.loads(Path('FMM-A1273-full-jacobian-root-surgery-result.json').read_text())
    H1=json.loads(Path('FMM-A1292-portfolio-new-seed-jacobians-result.json').read_text())
    choices=[H0[0],*H1]
    sel=set(map(int,sys.argv[1:]))if sys.argv[1:]else {0,1,2};out=[]
    for q,H in enumerate(choices):
        if q not in sel:continue
        S=load(H['source']);K=[{i:Q(v)for i,v in V}for V in H['kernel']]
        for h in range(3):
            G=groups(S,h);M=list(map(matrix,G));C=co.Counter();V=[]
            for g in ((h+1)%3,(h+2)%3):
                U=dirs(S,K,h,g)
                for j,X in enumerate(U):
                    V0=changes(S,G,h,X)
                    if not V0:continue
                    Z=sum(len(A)for A in V0.values())
                    if len(V0)>18 or Z>420:continue
                    meta=dict(seed=q,id=f'{g}-{j}')
                    d,e=check(S,G,M,V0,h,meta,C)
                    if d and e<=3:V.append((g,j,V0,d,e))
            print(q,h,'singles',dict(C),'viable',len(V),flush=True)
            D=co.Counter()
            for (g,i,U,u0,e0),(f,j,W,v0,e1)in it.combinations(V,2):
                if len(U.keys()|W.keys())>16 or not U.keys()&W.keys():continue
                for s in (-1,1):
                    R={k:U.get(k,{}).copy()for k in U.keys()|W.keys()}
                    for k,A in W.items():m.add(R[k],A,s)
                    check(S,G,M,{k:A for k,A in R.items()if A},h,dict(seed=q,id=f'{g}-{i}--{f}-{j}--{s}'),D)
            print(q,h,'pairs',dict(D),flush=True)
            out.append(dict(seed=q,bank=h,single=dict(C),pair=dict(D)))
    with Path(f'FMM-A1300-affine-fixed-ray-matrix-pencil-transfer-{"-".join(map(str,sorted(sel)))}-result.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
