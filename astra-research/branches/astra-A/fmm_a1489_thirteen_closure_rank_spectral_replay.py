"""Rigorous rank of the final 13-term one-plus closure in the width21 core."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1360_rectangular_native_scalar_splits import find
from fmm_a1334_independent_spectral_pin_replay import reductions
from fmm_a1473_two_width10_sides_relative_spectral import flags
def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 C=next(J for ij,J in D['one']if sum(len(M[k])for k in J)==13)
 U=[F for k in C for F in M[k]];base=tensor(U);X,d=compact(base);Y={t:sp.Rational(v)for t,v in X.items()};P=[]
 for j in range(3):
    R,h0,h1=next(find(Y,d));assert h0[0]!=h1[0]
    Z=Y.copy()
    for t in it.product(*(R[h].keys()for h in range(3))):
        z=Z.get(t,0)-sp.prod(R[h][t[h]]for h in range(3))
        if z:Z[t]=z
        else:Z.pop(t,None)
    for h,v in (h0,h1):
        a,b=(h+1)%3,(h+2)%3;P0=co.defaultdict(lambda:sp.Integer(0))
        assert sum(z*v.get(i,0)for i,z in R[h].items())
        for t,z in Z.items():P0[t[a],t[b]]+=z*v.get(t[h],0)
        assert not any(P0.values())
    Y,J=reductions(Z);d=list(map(len,J));P.append(dict(factors={h:{i:str(q)for i,q in V.items()}for h,V in R.items()},dual=[h0,h1],shape=d,residual=[[t,str(z)]for t,z in Y.items()]))
 assert d==[7,7,7] and len(P)==3
 F,Z=flags({t:Q(v)for t,v in Y.items()})
 assert all(U['preserved'] and U['comm4']==4 and len(U['pins'])==1 for U in F)
 P0=[[{i:Q(v)for i,v in W}for W in U['pins'][0]]for U in F]
 assert all(len({m.ray(W[h])for W in P0})==3 for h in range(3))
 V=Z.copy();m.add(V,tensor(P0),-1)
 U,d=compact(V);r,c=commutator(U,d,10);K=[]
 for g in range(3):
    for p in range(1,d[g]):
      q,f=koszul(U,d,g,p);r=max(r,q);K.append([g,p,q,f])
 assert r>=7
 Z=dict(closure=C,scalar_peels=P,spectral=F,spectral_residual_shape=d,spectral_residual_lower=r,comm=c,koszul=K,exact_rank=13)
 with Path('FMM-A1489-thirteen-closure-rank-spectral-replay-result.json').open('x')as file:json.dump(Z,file,indent=2,default=str)
 print('13 closure exact: 3 scalar peels, 3 forced spectral pairs, residual rank >=',r,flush=True)
if __name__=='__main__':main()
