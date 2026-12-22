"""Use kernel/image eigencharacters to pin genuine triples simultaneously (rank-nine hypothesis)."""
import itertools as it,json,collections as co
from pathlib import Path
from fractions import Fraction as Q
import sympy as s
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1332_width10_forced_spectral_flags import get
def extract():
    H=next(E for E in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if E['index']==59)
    X={tuple(t):Q(v)for t,v in H['compact_tensor']}
    R=[];K=X.copy()
    for h,L,R0 in get():
        a,b=(h+1)%3,(h+2)%3
        M=[s.zeros(7)for _ in range(7)]
        for t,c in X.items():M[t[h]][t[a],t[b]]=s.Rational(c)
        z,T=next((z,T) for z in range(1,10) if (T:=sum((z**i*A for i,A in enumerate(M)),s.zeros(7))).det())
        c,k=next((c,k)for c,k,_ in L if c in {c2 for c2,l,_ in R0})
        r=next(r for c2,r,_ in R0 if c2==c)
        c,k,r=(s.Matrix(list(map(s.Rational,x)))for x in (c,k,r))
        ell=r.T*T.inv();v=(ell*k)[0]
        assert v
        v*=sum(z**i*j for i,j in enumerate(c))
        c=c/v
        F=[None]*3;F[h],F[a],F[b]=c,k,r
        F=[{i:Q(v)for i,v in enumerate(f)if v}for f in F]
        for t in it.product(*(f.keys()for f in F)):
            K[t]=K.get(t,Q(0))-F[0][t[0]]*F[1][t[1]]*F[2][t[2]]
            if not K[t]:del K[t]
        R.append(dict(mode=h,factors=[[[i,str(v)]for i,v in f.items()]for f in F]))
    return X,K,R
def main():
    X,K,R=extract()
    print('forced',R)
    C,d=compact(K)
    print('residual',len(K),'compact',d,len(C))
    print('commutator',commutator(C,d,7))
    print('Koszul',[(h,p,*koszul(C,d,h,p))for h in range(3)for p in range(1,d[h])])
    with Path('FMM-A1333-width10-split-forced-cycle-triples-result.json').open('x')as f:
        json.dump(dict(forced=R,residual=[[t,str(v)]for t,v in K.items()],compact=[[t,str(v)]for t,v in C.items()],shape=d),f,indent=2);f.write('\n')
if __name__=='__main__':main()
