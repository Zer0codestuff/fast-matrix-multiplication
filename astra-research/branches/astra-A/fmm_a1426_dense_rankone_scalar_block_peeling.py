"""Use the dense clean-slice conflicts as exact separated scalar blocks."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
from fmm_a1336_common_line_substitution import square_slices
from fmm_a1334_independent_spectral_pin_replay import readtensor,reductions
from fmm_a1240_pole_packet_ranks import koszul,commutator

def slice_locus(M):
 n=len(M);x=sp.symbols('x:'+str(n));B=sum((u*A for u,A in zip(x,M)),sp.zeros(M[0].rows,M[0].cols));L=set()
 for i,j in it.product(it.combinations(range(B.rows),2),it.combinations(range(B.cols),2)):
    a=sp.expand(B[i[0],j[0]]*B[i[1],j[1]]-B[i[0],j[1]]*B[i[1],j[0]])
    if a:L.add(sp.Poly(a,*x).monic().as_expr())
 G=sp.groebner(sorted(L,key=str),*x,domain=sp.QQ,order='grevlex')
 for i in range(n):
    zero={**dict.fromkeys(x[:i],0),x[i]:1};a=x[i+1:];E=[z.subs(zero)for z in G.exprs]
    if a:
        Q0=sp.groebner(E,*a,domain=sp.QQ)
        if Q0.exprs==[1]:continue
        R=sp.solve(Q0.exprs,a,dict=True)if Q0.exprs else [{}]
    else:R=[{}]if not any(E)else []
    for R0 in R:
        U0={**zero,**R0};V=[z.subs(U0)for z in x]
        free=set().union(*(z.free_symbols for z in V))
        for t in (it.product([0,1,-1],repeat=len(free))if len(free)<=3 else [tuple([0]*len(free))]):
            U=[z.subs(dict(zip(sorted(free,key=str),t)))for z in V]
            if not all(z.is_Rational for z in U):continue
            yield U

def opts(T,d,prior=None):
 R=[]
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3; M=[sp.zeros(d[a],d[b])for _ in range(d[h])];
    for t,z in T.items():M[t[h]][t[a],t[b]]=z
    for v in prior[h]if prior is not None else slice_locus(M):
        N=sum((z*B for z,B in zip(v,M)),sp.zeros(d[a],d[b]))
        assert N.rank()==1
        i,j=next((i,j)for i,j in it.product(range(N.rows),range(N.cols))if N[i,j])
        Q=[None]*3;Q[h]=sp.Matrix(v);Q[a]=N[:,j];Q[b]=N[i,:].T/N[i,j]
        R.append((h,Q))
 for (g,U),(h,V)in it.combinations(R,2):
    if g==h:continue
    a=3-g-h
    p=U[g].dot(V[g]);q=V[h].dot(U[h])
    if not p:assert not q;continue
    assert q and p*V[a]==q*U[a]
    F=[None]*3;F[a]=U[a]/p;F[g]=V[g];F[h]=U[h]
    # contraction by U[g] or V[h] agrees exactly.
    assert U[g].dot(F[g])*F[a]==U[a] and V[h].dot(F[h])*F[a]==V[a]
    yield F,[(g,U[g]),(h,V[h])]
def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())
 R0=json.loads(Path('FMM-A1425-dense-clean-slice-loci-augment-result.json').read_text())
 R=[]
 for idx in (1,4):
    Z=next(A for A in H if A['idx']==idx);A0=next(A for A in R0 if A['idx']==idx)
    prior=[[[sp.Rational(z)for z in v]for v in R['rays']]for R in A0['proof']]
    T=readtensor(Z['residual']);d=Z['shape'];S=[]
    for j in range(8):
        A=next(iter(opts(T,d,prior if not j else None)),None)
        if A is None:break
        U,Y=A;V=T.copy()
        for t in it.product(*(range(len(W))for W in U)):
            q=sp.expand(V.get(t,0)-sp.prod(W[i]for W,i in zip(U,t)))
            if q:V[t]=q
            else:V.pop(t,None)
        for h,a in Y:
            K=collections=co.defaultdict(lambda:sp.Integer(0))
            for t,z in V.items():K[(*t[:h],*t[h+1:])]+=z*a[t[h]]
            assert not any(K.values())
        T,J=reductions(V);d=list(map(len,J));X={k:Q(v)for k,v in T.items()}
        r,c=commutator(X,d,40);K=[]
        for h in range(3):
            for p in (1,2,3,4):
                if p>=d[h]:continue
                q,m=koszul(X,d,h,p);r=max(q,r);K.append([h,p,q,m])
        print(idx,'after',j+1,'shape',d,'lb',r,'original LB',r+j+1,flush=True)
        S.append(dict(terms=[list(map(str,v))for v in U],duals=[[i,list(map(str,a))]for i,a in Y],projection=J,lower=r,tensor=[[t,str(z)]for t,z in T.items()],koszul=K))
        if r+j+1>=len(Z['indices']):break
    R.append(dict(idx=idx,pins=S,shape=d,tensor=[[t,str(z)]for t,z in T.items()]))
 with Path('FMM-A1426-dense-rankone-scalar-block-peeling-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
