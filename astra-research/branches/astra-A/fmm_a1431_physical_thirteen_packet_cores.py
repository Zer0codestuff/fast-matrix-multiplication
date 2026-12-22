"""Isolate and replay the actual nine-packet two-plus neighborhood, with two exact seeds."""
from pathlib import Path
import itertools as it,json,collections as co,gzip
from fractions import Fraction as Q
import sympy as sp
import fmm_a1237_portal_native_shears as m
from fmm_a1239_portal_laurent_pole_packets import addatom
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul,marginal_pivots
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1360_rectangular_native_scalar_splits import find
from fmm_a1334_independent_spectral_pin_replay import reductions

def main():
 P=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))['packet_basis']
 S=m.evaluation(m.A['base']);F=[]
 for k in (10,11,12,13):
    H=json.loads(Path(f'FMM-A1422-exact-physical-coverage-{k}.json').read_text())
    I=set().union(*(set(row[1])for row in H['path']));J=sorted({i for j in I for i in P[j]['I']})
    G=[[{i:Q(v)for i,v in W}for W in U]for U in H['formula']]
    D=co.Counter(factor_key([S[i]for i in range(len(S))if i not in J]));U=[]
    for A in G:
        K=factor_key([A])[0]
        if D[K]>0:D[K]-=1
        else:U.append(A)
    assert not any(D.values()) and len(U)==len(J)+2
    T={};V={}
    for i in J:addatom(T,S[i])
    for A in U:addatom(V,A)
    assert T==V
    N=marginal_pivots(T);R=[{i:j for j,i in enumerate(B)}for B in N]
    V,d=compact(T);base=[]
    for A in (U,[S[i]for i in J]):
        K=[[[[r[i],str(z)]for i,z in W.items()if i in r]for r,W in zip(R,U0)]for U0 in A]
        assert all(all(W for W in U0)for U0 in K);base.append(K)
    r,c=commutator(V,d,30);K=[]
    for h in range(3):
        for p in (1,2,3,4):
            if p>=d[h]:continue
            u,v=koszul(V,d,h,p);r=max(r,u);K.append([h,p,u,v])
    X={t:sp.Rational(v)for t,v in V.items()};A=list(find(X,d));F0=[];d0=d
    for _ in range(5):
        if not A:break
        B,C,D=A[0];Y=X.copy()
        for t in it.product(*(B[h].keys()for h in range(3))):
            z=Y.get(t,0)-sp.prod(B[h][t[h]]for h in range(3))
            if z:Y[t]=z
            else:Y.pop(t,None)
        X,N0=reductions(Y);d0=list(map(len,N0))
        F0.append(dict(factors={h:{i:str(z)for i,z in W.items()}for h,W in B.items()},indices=N0,rows=[C,D]))
        A=list(find(X,d0))
    print(k,'active',len(J),d,'lb',r,'further peels',len(F0),'after',d0,'target',len(J)-len(F0)-1,flush=True)
    F.append(dict(packet_count=k,origin=J,shape=d,indices=N,lb=r,comm=c,koszul=K,seed=base[0],stock=base[1],tensor=[[t,str(z)]for t,z in V.items()],peels=F0,peeled_shape=d0,peeled=[[t,str(z)]for t,z in X.items()]))
 with Path('FMM-A1431-physical-thirteen-packet-cores-result.json').open('x')as file:json.dump(F,file,indent=2)
if __name__=='__main__':main()
