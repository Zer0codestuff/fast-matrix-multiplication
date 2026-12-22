"""Hybrid Strassen flattenings in the 6³ family remaining after three protected pins."""
from pathlib import Path
import itertools as it,json,random,time,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1484_two_bridge_after_protected_pins import make
from fmm_a1460_quotient_shared_line_affine_koszul import cols,nspace,kcols,transpose
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue

def simple(T):return {t:Q(sp.prod(T[h][t[h]]for h in range(3)))for t in it.product(*(range(len(F))for F in T))if all(T[h][t[h]]for h in range(3))}
def proj(T,h,A):return {t:Q(z)for t,z in project(T,h,A).items()}
def triples(h,F,B):
    W=sp.Matrix.hstack(*B[h],*(A[h]for g,A in F if h in A));Q0=W.T.nullspace();V=list(sp.eye(6).columnspace())
    yield from [(*Q0,a)for a in V]
    for k in (3,2,1,0):
        L=[*B[h],*(A[h]for g,A in F if h in A)]
        for I in it.combinations(L,k):
            if k:
                N=sp.Matrix.hstack(*I).T.nullspace()
            else:N=V
            yield from it.combinations(N,3)
    r=random.Random(1496+h)
    for i in range(150):
        yield tuple(sp.Matrix([r.randint(-1,1)for j in range(6)])for k in range(3))
def run(side,t0):
    T,F,B=make(side);N0=[6]*3;N=[*cols([A for h,A in F],N0),[simple(L)for L in it.product(*B)]]
    assert len(N)==4
    stats=co.Counter();best=0
    for h in range(3):
      d0=[6]*3;d0[h]=3;seen=set()
      for A in triples(h,F,B):
        if time.monotonic()-t0>110:break
        W=sp.Matrix.hstack(*A).T;Q0,p=W.rref()
        if len(p)<3:continue
        L=tuple(Q0)
        if L in seen:continue
        seen.add(L);stats['slice_spaces']+=1
        Y=proj(T,h,A);V=kcols(Y,d0,h,1)
        if len(dependencies(V,m.P)[0])<=12:continue
        stats['possible']+=1
        Q1=[[kcols(T0,d0,h,1)for Q0 in X if (T0:=proj(Q0,h,A))]for X in N]
        N1=[[W for A0 in X for W in transpose(A0)]for X in Q1]
        N2=[[W for A0 in X for W in A0 if W]for X in Q1]
        for I in it.product(range(2),repeat=4):
            K=nspace([W for q,v in enumerate(I)if v for W in N1[q]],len(V))
            if len(K)<=12:continue
            R=pivots(W for i,v in enumerate(I)if not v for W in N2[i])
            if 18-len(R)<=12:continue
            O=[]
            for B0 in K:
                U={}
                for j,q in B0.items():m.add(U,V[j],q)
                O.append(residue(U,R))
            rr=len(dependencies(O,m.P)[0])
            if rr>best:
                best=rr;print(side,'best',rr,'axis',h,'split',I,flush=True)
            if rr>=13:
                return dict(side=side,h=h,forms=[list(map(str,W))for W in A],split=I,rank=rr,stats=stats)
    return dict(side=side,best=best,stats=stats)
def main():
 t0=time.monotonic();R=[run(0,t0),run(1,t0)]
 print(R,flush=True)
 with Path('FMM-A1496-six-core-hybrid-strassen-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
