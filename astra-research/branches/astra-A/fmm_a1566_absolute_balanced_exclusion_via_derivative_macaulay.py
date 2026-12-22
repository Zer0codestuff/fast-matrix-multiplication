"""Absolute (not merely rational) exclusion of balanced quartic splits in sampled 8-minors."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from flint import nmod_mat

def canon(a):
    d0=sp.ilcm(*(v.q for v in a.coeffs()));return sp.Poly(d0*a.as_expr(),*a.gens,domain=sp.ZZ).primitive()[1]

def mac(f,degree,p):
    d=f.total_degree();k=degree-d+1
    mon=[(i,j,degree-i-j)for i in range(degree+1)for j in range(degree-i+1)];pos={m:i for i,m in enumerate(mon)}
    base=[(i,j,k-i-j)for i in range(k+1)for j in range(k-i+1)]
    J=[]
    for x in f.gens:
        df=f.diff(x)
        row=[]
        for a,b,c in base:
            v=[0]*len(mon)
            for (i,j,k),z in df.terms():v[pos[a+i,b+j,c+k]]=int(z)%p
            J.append(v)
    return nmod_mat(J,p).rank(), len(mon)

def main():
    H=json.loads(Path('FMM-A1565-L-pair-shift-balanced-minor-pilot-result.json').read_text())
    X=sp.symbols('p q r');R=[]
    for i,W in enumerate(H):
        K=W['candidate'];assert K is not None
        F=canon(sp.Poly(sp.prod(sp.sympify(v)**e for v,e in K['factors']),*X,domain=sp.QQ));d=F.total_degree();assert d==8
        S=[]
        for p in (101,103,127,131,137,139,149):
            q,n=mac(F,14,p);S.append(dict(p=p,degree=14,rank=q,columns=n,quotient=n-q))
            if n-q<16:break
        row=dict(sample=i,axis=W['shift'],w=W['v'],tests=S,absolute_excluded=S[-1]['quotient']<16)
        R.append(row);print(row,flush=True)
    with Path('FMM-A1566-one-free-L-pair-absolute-Macaulay-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
