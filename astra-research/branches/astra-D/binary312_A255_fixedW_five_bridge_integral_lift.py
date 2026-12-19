"""Lift the five-product nonlinear W-transfer by exact paired-basis selection."""
import json,sys
from itertools import product
from pathlib import Path
from math import gcd
import sympy as sp
from binary312_trade_census import bits,N,D,target,exact
from binary312_patch_relations import outer
from binary312_pair_dep import Quotient
from verify_tensor import read,check

def ve(v):return sum((z&1)<<i for i,z in enumerate(v))
def detA(x):
    return int(sp.Matrix.hstack(*(sp.Matrix(v)for v in x)).det())
def work():
    A=json.loads(Path('../astra-A/FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json').read_bytes())
    Y=json.loads(Path('binary312_A255_fixedW_small_nonlinear_genuine.json').read_bytes())
    P=[64,65,210,295,305];d=len(P)
    X=[[A[k][i]for i in P]for k in 'uvw'];dAB=list(map(len,[Z[0]for Z in X]))
    B,W=X[1],X[2]
    base=[outer(ve(b),ve(w),63)for b,w in zip(B,W)]
    pair=Quotient(base)
    env=[]
    for i,w in enumerate(W):
        t=next(j for j,c in enumerate(w)if c);assert w[t] in (-1,1)
        G=[tuple(c*m[t]*w[t]for c in b)for b,m in zip(B,W)]
        R=set()
        for a,b in product(range(63),repeat=2):
            z=tuple(B[j][a]*W[j][b]-G[j][a]*w[b]for j in range(5))
            if any(z):R.add(z)
        evals=[]
        for z in product(range(-2,3),repeat=5):
            if not any(z):continue
            if next(c for c in z if c)<0:continue
            if any(sum(a*b for a,b in zip(z,r))for r in R):continue
            vec=tuple(sum(z[j]*G[j][a]for j in range(5))for a in range(63))
            assert any(vec)
            evals.append((z,vec))
        env.append((R,evals))
    out=[]
    for a,y in enumerate(Y):
        assert y['slotset']==P
        T=y['scheme'];top=[]
        for i,k in enumerate(P):
            b=T[k][1];w=T[k][2];assert ve(W[i])==w
            r,t=pair.reduce(outer(b,w,63));assert not r
            V=[(s,B)for s,B in env[i][1]if ve(B)==b]
            assert all(ve(s)==t for s,b in V)
            V.sort(key=lambda t:(max(map(abs,t[1])),sum(bool(c)for c in t[1]),sum(map(abs,t[0])),t))
            top.append(V)
        sizes=list(map(len,top));print('alt',a,'domains',sizes,flush=True)
        if not all(sizes):continue
        best=None;res=None;tested=0
        for S in product(*top):
            tested+=1
            L=sp.Matrix.hstack(*(sp.Matrix(t[0])for t in S))
            det=int(L.det());assert det&1
            if abs(det)!=1:continue
            V0=sp.Matrix(X[0]).T*L.inv().T
            U0=[list(map(int,r))for r in V0.T.tolist()]
            assert all(V0[i,j]==U0[j][i] for i,j in product(range(V0.rows),range(V0.cols)))
            B0=[list(t[1])for t in S]
            P0=[z for t in U0+B0 for z in t];obj=(max(map(abs,P0)),sum(abs(z)>1 for z in P0),sum(bool(z) for z in P0))
            if best is None or obj<best:best=obj;res=(L,U0,B0,det)
        if not res:continue
        L,U0,B0,det=res
        Z={k:[list(x)for x in A[k]]for k in 'uvw'};Z.update(n=A['n'],m=A['m'])
        for i,k in enumerate(P):
            Z['u'][k]=U0[i];Z['v'][k]=B0[i]
        assert all([ve(Z[k][i])for k in 'uvw']==T[i]for i in range(313))
        J=Path(f'FMM-D32-A255-five-bridge-alt{a}.json');J.write_text(json.dumps(Z,separators=(',',':'))+'\n')
        dims,terms,_,_,sha=read(J);r=check(dims,terms,'ZT'if best[0]==1 else 'Z')
        assert r['violations']==0 and r['active_products']==313
        rec=dict(name=J.name,alt=a,sha=sha,slot_ids=P,phase_bound=best,rankdet=det,matrix=[[int(x)for x in z]for z in L.tolist()],count_tried=tested,verification=r)
        out.append(rec);print(rec,flush=True)
    Path('binary312_A255_fixedW_five_bridge_integral_lift_result.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':work()
