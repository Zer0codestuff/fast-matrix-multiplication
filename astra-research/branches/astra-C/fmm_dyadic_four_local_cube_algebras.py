"""Finite models for four normalized p-adically coalescent cubes."""
import argparse,json
from itertools import product,combinations
from functools import reduce
from operator import xor
from pathlib import Path
from fmm_binary_cyclic_diagonal_template import bits,rankrows
from fmm_dyadic_two_tangents_core_f2 import r1

def algebra(n,kind,mulcode=0):
    # Unit e0. m = <e1,...>. Slope m^2 models dimensions 0,1, or curvilinear.
    tab=[[0]*n for _ in range(n)]
    for i in range(n):tab[0][i]=tab[i][0]=1<<i
    if kind=='curvilinear':
        for i,j in product(range(1,n),repeat=2):tab[i][j]=(1<<(i+j)) if i+j<n else 0
    elif kind=='embedded2':
        assert n==4
        for k,(i,j) in enumerate(((1,1),(1,2),(2,2))):tab[i][j]=tab[j][i]=8 if mulcode>>k&1 else 0
    def mult(a,b):
        return reduce(xor,(tab[i][j] for i,j in product(bits(a),bits(b))),0)
    return mult

def closure(vals,mul):
    U={reduce(xor,(x for i,x in enumerate(vals) if k>>i&1),0) for k in range(1<<len(vals))}
    while True:
        S={mul(x,y) for x,y in product(U,repeat=2)}
        V={a^b for a,b in product(U,S)}
        if V==U:return U
        U=V

def candidates(n,kind,k):
    mul=algebra(n,kind,k)
    E=[[1]+[1<<i for i in range(1,n)]]
    if n==4:
        Ps={tuple(sorted((a,b,a^b))) for a,b in combinations((2,4,6,8,10,12,14),2) if a^b}
        E.extend([1,list(p)[0],list(p)[1]] for p in sorted(Ps))
    out=[]
    for basis in E:
        if len(closure(basis,mul))!=1<<n:continue
        X=[reduce(xor,(b for i,b in enumerate(basis) if j>>i&1),0) for j in range(1<<len(basis))]
        for ell,f in product(X,range(1,1<<n)):
            val=lambda z:(f&z).bit_count()%2
            if any(val(mul(ell,mul(y,y)^mul(ell,y))) for y in basis):continue
            r=rankrows(sum(val(mul(ell,mul(a,b)))<<i for i,b in enumerate(basis)) for a in basis)
            if r<3:continue
            T=sum(val(mul(mul(x,y),z))<<(len(basis)**2*i+len(basis)*j+l)
                  for (i,x),(j,y),(l,z) in product(enumerate(basis),repeat=3))
            out.append(dict(n=n,kind=kind,mulcode=k,basis=basis,ell=ell,lambda_mask=f,central_rank=r,tensor=T))
    return out

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    o=[]
    for n in (3,4):
        for kind in ('squarezero','curvilinear'):
            o+=candidates(n,kind,0)
    for k in range(1,8):o+=candidates(4,'embedded2',k)
    W={r1(*v):v for v in product(range(1,8),repeat=3)}
    D={0:()}
    for n in (1,2):
        for L in combinations(W,n):D.setdefault(reduce(xor,L),L)
    for r in o:
        if len(r['basis'])!=3:continue
        q=r['tensor']
        z=next((D[x]+D[q^x] for x in D if q^x in D),None)
        r['rank_le4_witness']=None if z is None else [W[t] for t in z]
        if z is not None:assert reduce(xor,z)==q and len(z)<=4
    Path(a.out).write_text(json.dumps(o,indent=2));print('models',len(o),'unknown_or_rk_gt4',sum(not r.get('rank_le4_witness') for r in o))
