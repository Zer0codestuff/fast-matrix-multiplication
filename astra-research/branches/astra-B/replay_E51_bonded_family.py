"""Parametric replay for one E51 C-bonded leaf inside a Strassen wrapper."""
from pathlib import Path
from itertools import product
from random import Random
from math import comb
import json,time,sys
from replay_E51_punctured_51x62x61 import archive,leaf
from replay_E51_coupled_51x62x62 import RULES,P,z,mul,section,outer_certificate
from B_irregular_winograd_cost import cost
HERE=Path(__file__).resolve().parent

def run(d,k,s):
    start=time.monotonic();outer_certificate();assert 2<=k and 1<=s and k+s<=d-4
    n=2*d+1;a=2*d-k;b=a-s;nb=min(s,k-1)
    R=(8*d**3+54*d*d+76*d+9)//3
    e51=lambda k:R-2*d*d-6*d-k*(8*d+k)-2*comb(k,3)-d-2*k
    e43=lambda k:R-4*d*(d+1)-6*d-2-k*(6*d+4)-4*comb(k,2)-2*comb(k,3)-k*(d-k-1)
    p0=e51(k)-nb*(2*d-k-1)
    names=(f'{a}x{n}x{n}_m{p0}_Q_B-E51-synthetic-C-ghost-3-bond-structured-C-hole-bond'+'-'.join(map(str,range(3,4+nb))),
           f'{a}x{n}x{n}_m{e51(k)}_Q_B-E51-synthetic-C-ghost-3-final-structured',
           f'{b}x{n-1}x{n}_m{e43(k+s)}_Q_E37_A_row_fill-uniform-piA-incoming',
           f'{a}x{n}x{n}_m{e51(k)}_Q_B-E51-synthetic-C-ghost-3-final-structured',
           f'{b}x{n-1}x{n}_m{e43(k+s)}_Q_E37_A_row_fill-uniform-piA-incoming',
           f'{a}x{n-1}x{n}_m{e43(k)}_Q_E37_A_row_fill-uniform-piA-incoming',
           f'{b}x{n}x{n}_m{e51(k+s)}_Q_B-E51-synthetic-C-ghost-3-final-structured')
    expect=[p0,e51(k),e43(k+s),e51(k),e43(k+s),e43(k),e51(k+s)]
    cut=((b,a),(n,n),(n,n-1));geom=cost(cut,'strassen');shapes=geom['local_leaves'];C=[];L=[];cache={}
    S=(a+b,2*n,2*n-1);m,n2,p=S
    for i,(name,S0,r) in enumerate(zip(names,shapes,expect,strict=True)):
        if name not in cache:cache[name]=archive(name,S0,r,tuple((3+t,b+t)for t in range(nb))if i==0 else None)
        T,c0=cache[name];C.append(T);L.append(c0)
    # P1 outputs C11+C22: none of its removed local coordinates is used.
    assert RULES[0][2]==(1,0,0,1)
    assert all(all(i>=cut[0][q//2] or j>=cut[2][q%2] for q,w in enumerate(RULES[0][2])if w)for i,j in L[0]['output_holes'])
    old=next((x for x in json.loads((HERE/'B-E51-COUPLED-AXCH-CLOSURE-cap64-wide-final.json').read_text())['results']if x[1]==sorted(S)),None)
    rng=Random(519700+m);A=[[tuple(rng.randrange(P)for _ in range(4))for _ in range(n2)]for _ in range(m)];B=[[tuple(rng.randrange(P)for _ in range(4))for _ in range(p)]for _ in range(n2)]
    A[0][0]=(0,1,0,0);B[0][0]=(0,0,1,0);assert mul(A[0][0],B[0][0])!=mul(B[0][0],A[0][0])
    Z=[[[0,0,0,0]for _ in range(p)]for _ in range(m)]
    for q,((ar,br,cr),R0,T) in enumerate(zip(RULES,shapes,C,strict=True)):
        aa,bb,cc=R0;V=leaf(R0,T,section(A,cut[0],cut[1],ar,aa,bb),section(B,cut[1],cut[2],br,bb,cc))
        for t,w in enumerate(cr):
            if not w:continue
            u,v=divmod(t,2);r= cut[0][u];c=cut[2][v];hi=cut[0][0]*u;hj=cut[2][0]*v
            for i,j in product(range(min(aa,r)),range(min(cc,c))):
                assert q or (i,j)not in L[0]['output_holes']
                D=Z[hi+i][hj+j];F=V[j*aa+i]
                for k0 in range(4):D[k0]+=w*F[k0]
        print('exact-local punctured hierarchy products',q+1,flush=True)
    for i,j in product(range(m),range(p)):
        V=[0,0,0,0]
        for k0 in range(n2):
            X=mul(A[i][k0],B[k0][j])
            for t,u in enumerate(X):V[t]+=u
        assert tuple(u%P for u in V)==tuple(u%P for u in Z[i][j]),(i,j)
    rec=dict(sorted_shape=sorted(S),evaluated_shape=S,products=sum(expect),matched_prior=None if old is None else old[3],additional_gain=None if old is None else old[3]-sum(expect),
        outer_coefficients_checked=64,partitions=cut,outer_masked_replay_atoms=geom['formal_masked_replay_atoms'],outer_linear=geom['outer_linear'],
        linear_count=geom['outer_linear']+sum(x['native_linear']+x['original_shape'][0]*x['original_shape'][2]-x['leaf_shape'][0]*x['leaf_shape'][2] for x in L),
        leaf_certificates=L,dense_noncommuting_outputs=m*p,dense_prime=P,elapsed=time.monotonic()-start)
    (HERE/f'B-E51-PUNCTURED-COMPOSITE-{"x".join(map(str,sorted(S)))}-m{sum(expect)}-d{d}k{k}s{s}.json').write_text(json.dumps(rec,indent=2)+'\n');print(rec,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:4]))
