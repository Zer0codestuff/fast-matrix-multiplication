"""Verifies the Segre sections by splitting every exact projective chart."""
import argparse,glob,json
from functools import reduce
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import Matrix,expand,groebner,symbols,QQ,factor_list,Poly,linsolve,sympify
from fmm_involution_hk_circuit import dense_source
from fmm_involution_hk_segre import go,go_arrays

def normalize(a):
    s=next(x for x in a if x!=0)
    return tuple(int(y)/s for y in a)

def bicliques(A,C):
    val=(A.tolist(),C.tolist())
    ds=[sorted(set(tuple(str(y/next(x for x in a if x!=0)) for y in map(QQ,a)) for a in v)) for v in val]
    lab=[[d.index(tuple(str(y/next(x for x in a if x!=0)) for y in map(QQ,a))) for a in v] for d,v in zip(ds,val)]
    L,R=lab;E=dict(zip(zip(L,R),range(11)));assert len(E)==11
    opts0={i:{j for (k,j) in E if k==i} for i in range(len(ds[0]))}
    gr=set()
    for q in range(1,len(ds[0])+1):
        for S in combinations(range(len(ds[0])),q):
            H=set.intersection(*(opts0[i] for i in S))
            if not H:continue
            F=tuple(k for k in range(len(ds[0])) if H<=opts0[k])
            gr.add((F,tuple(sorted(H))))
    out=[]
    for F,H in sorted(gr):
        A0=Matrix([[sympify(y) for y in ds[0][i]] for i in F])
        C0=Matrix([[sympify(y) for y in ds[1][i]] for i in H])
        out.append(dict(A=A0.tolist(),C=C0.tolist(),AK=A0.nullspace(),CK=C0.nullspace(),terms=[[E[i,j] for j in H] for i in F]))
    return out

def linear_branch(G,var):
    if any(not e.free_symbols and e!=0 for e in G):return
    if not var:
        yield (),()
        return
    polys=[g for g in G if Poly(g,*var,domain=QQ).total_degree()>1]
    branches=[]
    for g in polys:
        factors=factor_list(g)[1]
        todo=[f for f,m in factors]
        if len(todo)>=2 or (len(todo)==1 and factors[0][1]>=2):
            branches.append((g,todo))
    if polys:
        assert branches,('no rational factor to branch',G)
        g,todo=min(branches,key=lambda m:(len(m[1]),max(Poly(q,*var).total_degree() for q in m[1])))
        for f in todo:
            N=list(groebner(G+[f],var,order='grevlex',domain=QQ))
            yield from linear_branch(N,var)
        return
    l=list(linsolve(G,*var)) if G else [var]
    assert len(l)==1
    yield l[0],G

def affspan(v):
    S=sorted(set().union(*(h.free_symbols for h in v)),key=str)
    p0=v.subs({s:0 for s in S})
    V=[p0]+[v.diff(s) for s in S]
    return Matrix.hstack(*V).T.rref()[0][:Matrix.hstack(*V).rank(),:]

def is_inside(A,B):
    return A.col_join(B).rank()==B.rows

def verify_arrays(title,A,Y,C,stored):
    W=Matrix(np.einsum('ia,ic->aci',A,C).reshape(36,11).tolist())
    W0=W.T.nullspace()
    generated=go_arrays(A,Y,C);assert generated==stored
    x=symbols('x0:6');z=symbols('z0:6');out=[];rect=[]
    for chart in stored:
        i,j=chart['i'],chart['j'];var=x[i+1:]+z[j+1:]
        cert=[]
        for vals,G in linear_branch([sympify(e) for e in chart['generators']],var):
            a=Matrix((0,)*i+(1,)+vals[:5-i]);c=Matrix((0,)*j+(1,)+vals[5-i:])
            L,R=affspan(a),affspan(c)
            for k,l in product(range(L.rows),range(R.rows)):
                X=Matrix(36,1,list(L[k,:].T*R[l,:]))
                assert all(not (q.T * X)[0] for q in W0),(chart,a,c,L,R)
            rect.append((L,R))
            cert.append((a,c,L,R,G))
        out.append((i,j,cert))
    uniq=[]
    for L,R in rect:
        if not any(L==Q and R==T for Q,T in uniq):uniq.append((L,R))
    full=[(L,R) for L,R in uniq if not any((L!=Q or R!=T) and is_inside(L,Q) and is_inside(R,T) for Q,T in uniq)]
    final=[]
    for i,j,cert in out:
        rec=[]
        for a,c,L,R,G in cert:
            got=[k for k,(Q,T) in enumerate(full) if is_inside(L,Q) and is_inside(R,T)]
            assert got
            rec.append(dict(a=list(map(str,a)),c=list(map(str,c)),chart_linear_system=list(map(str,G)),rectangles=got))
        final.append(dict(i=i,j=j,certified=rec))
    ans=[]
    for L,R in full:
        costs=[]
        for k,l in product(range(L.rows),range(R.rows)):
            X=Matrix(36,1,list(L[k,:].T*R[l,:]))
            co,params=W.gauss_jordan_solve(X);assert not len(params)
            costs.append([str(s) for s in co])
        ans.append(dict(A=[list(map(str,row)) for row in L.tolist()],C=[list(map(str,row)) for row in R.tolist()],
                        coeffs=costs,basis_supports=[[i for i,y in enumerate(row) if y!='0'] for row in costs]))
    return dict(src=title,rectangles=ans,charts=final)

def verify(path,stored):return verify_arrays(Path(path).name,*dense_source(path)[:3],stored)

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--infile',default='C-FMM-70-HK-projective-Segre-charts.json');a=P.parse_args()
    digest={r['src']:r['charts'] for r in json.loads(Path(a.infile).read_text())}
    paths=sorted(glob.glob('../../../.local/ref/FastMatrixMultiplication/schemes/**/2x2x3_m11*.json',recursive=True))
    out=[verify(f,digest[Path(f).name]) for f in paths]
    Path(a.out).write_text(json.dumps(out,indent=2))
    print([(r['src'],[(len(g['A']),len(g['C']),g['basis_supports']) for g in r['rectangles']]) for r in out])
