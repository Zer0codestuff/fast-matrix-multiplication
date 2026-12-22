"""Recompute the two clean-pin matrix cuts by exact dense block ranks."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1334_independent_spectral_pin_replay import readtensor
from fmm_a1336_common_line_substitution import square_slices

def ray(W):
    a=next(x for x in W if x);return tuple(v/a for v in W)
def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())
 D=json.loads(Path('FMM-A1413-clean-slice-catalogue-new-cores-result.json').read_text())
 A=json.loads(Path('FMM-A1415-clean-slices-reduce-two-plus-cores-result.json').read_text())
 B=json.loads(Path('FMM-A1419-clean-pins-full-matrix-annihilator-choices-result.json').read_text());R=[]
 for idx in (2,3):
    K=next(r for r in D if r['idx']==idx);T=next(r for r in H if r['idx']==idx)
    D0=T['shape'];Y=readtensor(T['residual'])
    L=[(W['contraction'],[sp.Matrix([sp.Rational(W['vectors'][str(h)].get(str(i),0))for i in range(D0[h])])for h in range(3)])for W in K['clean']]
    for h in range(3):
        F=square_slices(Y,D0,h);a,b=(h+1)%3,(h+2)%3;N=[]
        for g,U in L:
            if g==h:
                assert sum((z*M for z,M in zip(U[h],F)),sp.zeros(D0[a],D0[b]))==U[a]*U[b].T
                N.append(sp.Matrix(list(U[a]*U[b].T)))
            else:
                for q,V in L:
                    if q==h:assert not V[q].dot(U[h])
        assert sp.Matrix.hstack(*N).rank()==len(N)
    V=next(r for r in A if r['idx']==idx);Z=next(r for r in B if r['idx']==idx)
    assert Z['closed']
    h=Z['tests'][-1]['mode'];d=V['shape'];b,c=(h+1)%3,(h+2)%3
    P=[{int(g):tuple(map(sp.Rational,z))for g,z in W.items()}for W in V['pin_vectors']]
    S=list(dict.fromkeys(ray(W[h])for W in P if h in W))
    J=Z['tests'][-1]['best']['selected']
    K=sp.Matrix([S[j]for j in J]).nullspace()
    Q=sp.Matrix.hstack(*(sp.Matrix(list(sp.Matrix(W[b])*sp.Matrix(W[c]).T))for W in P if h not in W))
    E=list(Q.columnspace())
    for W in P:
        if h not in W or ray(W[h])in [S[j]for j in J]:continue
        if b in W:E.extend(sp.Matrix(list(sp.Matrix(W[b])*sp.eye(d[c])[j,:]))for j in range(d[c]))
        else:E.extend(sp.Matrix(list(sp.eye(d[b])[:,i]*sp.Matrix(W[c]).T))for i in range(d[b]))
    E=sp.Matrix.hstack(*E);r=E.rank()
    T0=readtensor(V['tensor']);W=[sp.Matrix(d[b],d[c],lambda i,j:T0.get(tuple({h:s,b:i,c:j}[g]for g in range(3)),0))for s in range(d[h])]
    U=[sp.Matrix(list(sum((z*A for z,A in zip(K0,W)),sp.zeros(d[b],d[c]))))for K0 in K]
    U0=sp.Matrix.hstack(E,*U);r0=U0.rank()-r
    assert r0==Z['tests'][-1]['best']['rank']>V['allowance']
    ip=list(U0.rref()[1]);jp=list(U0[:,ip].T.rref()[1]);m=U0.extract(jp,ip).det()
    assert m
    R.append(dict(idx=idx,clean=len(L),target=V['allowance'],rank_nuisance=r,rank_joint=r0+r,rows=jp,cols=ip,det=str(m)))
    print(idx,len(L),'clean, nuisance',r,'rank difference',r0,flush=True)
 with Path('FMM-A1420-independent-clean-completion-cut-result.json').open('x')as file:json.dump(R,file,indent=2);file.write('\n')
if __name__=='__main__':main()
