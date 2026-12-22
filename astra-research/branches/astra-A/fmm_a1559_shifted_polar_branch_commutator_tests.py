"""Finite exact modular pilot on all eight shifted-polar branch patterns."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1522_completion_commutator_pilot import one

def main():
    F=json.loads(Path('FMM-A1556-adjacent-clean-polar-variation-certificate.json').read_text())
    Pol={x['neighbor']:[[int(sp.Rational(v))for v in S]for S in x['clean_polars']]for x in F}
    T={t:int(v)for t,v in exact().items()};r=random.Random(582573);R=[]
    for I in it.product(range(2),repeat=3):
        for exterior in (False,True):
            K=[]
            for j in range(7):
                delta=[r.randint(1,3)if exterior else 0 for h in range(3)]
                W=[]
                for h in range(3):
                    a=[r.randint(-2,2)for i in range(9)];u=Pol[h][I[h]];k=next(k for k,x in enumerate(u)if x)
                    assert abs(u[k])==1
                    a[k]=-sum(v*x for t,(v,x)in enumerate(zip(a,u))if t!=k)//u[k];assert sum(x*y for x,y in zip(a,u))==0
                    a[8]+=delta[h]*delta[(h+1)%3]
                    W.append([*a,delta[h]])
                V=T.copy()
                for h,U in enumerate(W):
                    for i,z in enumerate(U):
                        if z:V[tuple((i if g==h else 9 if g==(h+1)%3 else 8)for g in range(3))]=z
                d,c=one(V,16,48219+j);K.append(dict(w=W,rank=d,example=c))
            O=dict(branch=I,exterior=exterior,samples=K);R.append(O)
            print(I,exterior,[o['rank']for o in K],flush=True)
    with Path('FMM-A1559-shifted-polar-branch-commutator-tests-v2-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
