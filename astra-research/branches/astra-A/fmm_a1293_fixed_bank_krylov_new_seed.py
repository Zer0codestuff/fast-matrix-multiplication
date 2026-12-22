"""Fixed-bank rational completions of nontrivial pole-seed tangent directions."""
import sys
from pathlib import Path
from fractions import Fraction as Q
import collections as co,itertools as it,math,json
import sympy as sp
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load,native,rankadd,modpoly
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
def normalize(S,D,h,g):
    # Literal gauge D_h=0 is possible iff its projection onto each F_h ray vanishes.
    Z=D.copy();b=3-h-g
    for i,F in enumerate(S):
        k=min(F[h]);a=D.get(108*i+36*h+k,0)/F[h][k]
        if a:
            m.add(Z,{108*i+36*h+z:v for z,v in F[h].items()},-a)
            m.add(Z,{108*i+36*b+z:v for z,v in F[b].items()},a)
        k=min(F[g]);a=Z.get(108*i+36*g+k,0)/F[g][k]
        if a:
            m.add(Z,{108*i+36*g+z:v for z,v in F[g].items()},-a)
            m.add(Z,{108*i+36*b+z:v for z,v in F[b].items()},a)
    return Z
def samebank(S,K,h,g):
    R=[]
    for X in K:
        D=X.copy()
        for i,F in enumerate(S):
            k=min(F[h]);a=X.get(108*i+36*h+k,0)/F[h][k]
            if a:m.add(D,{108*i+36*h+z:v for z,v in F[h].items()},-a)
        R.append({j:v for j,v in D.items()if (j%108)//36==h})
    _,Z=dependencies(R)
    V=[]
    for D in Z:
        X={}
        for i,v in D.items():m.add(X,K[i],v)
        U=normalize(S,X,h,g)
        assert not any((j%108)//36==h for j in U)
        V.append(U)
    return V
def quotient(S,X,h,g):
    Y=co.defaultdict(dict)
    for k,c in X.items():
        i,j=divmod(k,108)
        if j//36==g:Y[i][j%36]=c
    ids=sorted(Y);C0=pivots(m.paired([] ,0))
    V0=[outer(F[g],F[h])for F in S]
    base=pivots(F for i,F in enumerate(V0)if i not in Y)
    assert len(base)==len(S)-len(Y)
    D0=[residue(V0[i],base)for i in ids]
    D1=[residue(outer(Y[i],S[i][h]),base)for i in ids]
    D={};n=len(ids)
    def subp(R,K):
        x={}
        for k,(A,Z) in D.items():
            a=R.get(k,0)
            if a:m.add(R,A,-a);m.add(K,Z,-a);m.add(x,Z,a)
        return R,x,K
    for j,V in enumerate(D0):
        R,x,K=subp(V.copy(),{j:Q(1)})
        assert R
        k=min(R);a=R[k];D[k]=({i:v/a for i,v in R.items()},{i:v/a for i,v in K.items()})
    A=[];B=[]
    for V in D1:
        R,x,K=subp(V.copy(),{})
        A.append(x);B.append(R)
    b=3-h-g
    Y0=[{j:S[i][b].get(t,0)for j,i in enumerate(ids)if S[i][b].get(t,0)}for t in range(36)]
    return ids,A,B,[z for z in Y0 if z],Y
def apply(A,v):
    D={}
    for j,c in v.items():m.add(D,A[j],c)
    return D
def check(A,B,Y):
    V=Y
    for j in range(len(A)):
        if any(apply(B,v)for v in V):return j
        V=[apply(A,v)for v in V]
    return None
def axis_eval(S,ids,h,g,Y,t):
    T=[[V.copy()for V in F]for F in S]
    for i in ids:m.add(T[i][g],Y[i],t)
    return T
def coordinate_target(C,f):
    """Solve exact basis expansion with possibly dependent columns."""
    R=dependencies(C+[f])[1]
    d=next((x for x in R if x.get(len(C))),None)
    if d is None:return
    q=d.pop(len(C))
    return {i:-v/q for i,v in d.items()}
def formula_at(S,T,h,g):
    b=3-h-g
    D=[outer(U[g],U[h])for U in T]
    want=[{} for _ in range(36)]
    for F in S:
        A=outer(F[g],F[h])
        for j,c in F[b].items():m.add(want[j],A,c)
    K=[]
    for j,Z in enumerate(want):
        a=coordinate_target(D,Z)
        if a is None:return
        K.append(a)
    for i,F in enumerate(T):F[b]={j:V[i]for j,V in enumerate(K)if i in V}
    U=[F for F in T if all(F)];m.brent(U)
    return U
def main():
    q=int(sys.argv[1])
    H=json.loads(Path('FMM-A1292-portfolio-new-seed-jacobians-result.json').read_text())[q]
    prefix=Path(H['source']).stem
    S=load(H['source']);K=[{i:Q(v)for i,v in R}for R in H['kernel']]
    result=[];t=sp.symbols('t')
    for h,g in it.permutations(range(3),2):
        N=samebank(S,K,h,g)
        B={};U=[]
        for tag,V in native(S):
            R=normalize(S,V,h,g)
            if any((j%108)//36==h for j in R):continue
            rankadd(modpoly(R),B)
        for X in sorted(N,key=lambda d:(len({k//108 for k in d}),len(d))):
            if rankadd(modpoly(X),B):U.append(X)
        print(h,g,'same bank tangent basis',len(N),'non-native',len(U),'total norm',len(B),flush=True)
        C=co.Counter();cand=[]
        for j,X in enumerate(U):
            ids,A,B0,Y,M=quotient(S,X,h,g)
            assert ids
            r=check(A,B0,Y);C[('krylov',r)]+=1
            if r is not None:assert r>=1
            if r is not None and len(ids)>18:continue
            n=len(A);D=sp.Matrix(n,n,lambda i,j:sp.Rational(A[j].get(i,0)))
            f=D.charpoly().as_poly()
            vals=[Q(-1/v)for v in sp.polys.polytools.ground_roots(f,f.gen)if v]
            for a in vals:
                V=[{i:Q(int(i==j))+a*A[j].get(i,0)for i in range(n)if Q(int(i==j))+a*A[j].get(i,0)}for j in range(n)]
                A2=[{n+i:v for i,v in W.items()}for W in B0]
                for i,W in enumerate(V):W.update(A2[i])
                ob=len(dependencies(V)[0]);C[('exception',n-ob)]+=1
                if ob==n:continue
                allowed=all(coordinate_target(V,W) is not None for W in Y)
                z=dict(axis=h,varied=g,direction=j,active=ids,t=str(a),n=n,drop=n-ob,compatible=allowed,integrates=(r is None))
                print('exception',z,flush=True);cand.append(z)
                if allowed:
                    T=axis_eval(S,ids,h,g,M,a);G=formula_at(S,T,h,g);assert G is not None and len(G)<len(S)
                    m.dump_tape(f'A1236/new-{prefix}-krylov-fixed-{h}-{g}-direction-{j}-exact-{len(G)}.json',G,z.copy())
                    if len(G)<=152:raise SystemExit('verified 152 or below')
        print(h,g,dict(C),flush=True)
        result.append(dict(fixed=h,varied=g,non_native=len(U),counts=[[list(k),v]for k,v in C.items()],exceptions=cand))
    with Path(f'FMM-A1293-krylov-new-seed-{q}-result.json').open('x')as file:json.dump(result,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
