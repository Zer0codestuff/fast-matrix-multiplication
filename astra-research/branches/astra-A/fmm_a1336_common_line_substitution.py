"""Find scalar blocks simultaneously in rows/columns under different slice orientations."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1334_independent_spectral_pin_replay import readtensor,combination,comm,reductions
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fractions import Fraction as Q
def square_slices(D,H,h):
    a,b=(h+1)%3,(h+2)%3;n=H[a]
    assert n==H[b]
    return [sp.Matrix(n,n,lambda i,j:D.get(tuple({h:s,a:i,b:j}[u]for u in range(3)),0))for s in range(H[h])]
def eigenlines(Q0,Y):
    V=sp.Matrix.hstack(*Q0);r=V.cols
    if not r:return {}
    ZZ=[]
    for A in Y:
        if sp.Matrix.hstack(V,A*V).rank()>r:return {}
        ZZ.append(V.gauss_jordan_solve(A*V)[0])
    assert all(not any(comm(A,B))for A,B in it.combinations(ZZ,2))
    t,W=max(((t,combination(ZZ,t))for t in it.chain((0,1,2,-1,-2,3,7,9),range(11,14))),key=lambda row:len(row[1].eigenvals()))
    R={}
    for _,_,vs in W.eigenvects():
        for v in vs:
            k=V*v; i=next(i for i,v in enumerate(k)if v)
            c=tuple((A*k)[i]/k[i]for A in Y)
            if all(A*k==w*k for A,w in zip(Y,c)):R.setdefault(c,[]).append(k)
    return R
def pin(X,shape,h):
    S=square_slices(X,shape,h)
    ref=next(((z,T)for z in [1,2,3,4,5,7,11,13,17,19,23,29,31]if (T:=combination(S,z)).det()),None)
    if ref is None:return [],None
    z,T=ref;Y=[M*T.inv()for M in S];n=shape[(h+1)%3]
    D=[comm(A,B)for A,B in it.combinations(Y,2)]
    a0=sp.Matrix.vstack(*D).nullspace();b0=sp.Matrix.hstack(*D).T.nullspace()
    Right=eigenlines(a0,Y);Left=eigenlines(b0,[A.T for A in Y])
    R=[]
    for c in Right.keys()&Left.keys():
        for a,b in it.product(Right[c],Left[c]):
            pair=(b.T*a)[0]
            if not pair:continue
            u=[None]*3;u[h]=sp.Matrix(c)/pair;u[(h+1)%3]=a;u[(h+2)%3]=T.T*b
            R.append(tuple(u))
    return R,dict(ref=z,det=str(T.det()),common=[len(a0),len(b0)],spectra=[len(Right),len(Left)])
def sub(X,u):
    Y=dict(X)
    for t in it.product(*(range(len(v))for v in u)):
        if not (v:=sp.prod(a[i]for a,i in zip(u,t))):continue
        R=Y.get(t,0)-v
        if R:Y[t]=R
        else:Y.pop(t,None)
    return Y
def tree(X,shape,R=None,path=()):
    if R is None:R=[]
    W,J=reductions(X);d=tuple(map(len,J));F=None
    for h in range(3):
        q,r=(h+1)%3,(h+2)%3
        if d[q]!=d[r] or not min(d):continue
        L,stat=pin(W,d,h)
        print('at',len(path),d,'h',h,'stat',stat,'pins',len(L),flush=True)
        for u in L:
            U=sub(W,u);V,D=reductions(U);D=list(map(len,D))
            r0,detail=commutator({t:Q(v)for t,v in V.items()},D,20)
            R.append(dict(path=path,h=h,shape=d,indices=J,factors=[list(map(str,k))for k in u],residual_shape=D,comm=r0,comm_minor=detail,
                          residual=[[k,str(v)]for k,v in V.items()]))
            print('new shape',D,'rank',r0,detail,flush=True)
            tree(U,D,R,path+(len(R),))
    return R
def main():
    H=json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text());out={}
    for i in [51,59]:
        A=next(x for x in H if x['index']==i);X=readtensor(A['compact_tensor'])
        out[i]=tree(X,A['shape'])
    with Path('FMM-A1336-common-line-substitution-result.json').open('x')as file:json.dump(out,file)
if __name__=='__main__':main()
