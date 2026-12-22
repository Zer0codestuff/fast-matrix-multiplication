"""Hybrid Strassen (three-slice) certificate for the seven-dimensional pinned quotient."""
from pathlib import Path
import itertools as it,json,collections as co,random,time
from fractions import Fraction as Q
import sympy as sp
from fmm_a1460_quotient_shared_line_affine_koszul import make,kcols,transpose,cols,nspace
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
import fmm_a1237_portal_native_shears as m
def candidates(E,h,n):
    V=[sp.eye(n)[:,i]for i in range(n)]
    G=[W[h]for W in E if h in W]
    for k in range(min(4,len(G)),-1,-1):
        for I in it.combinations(range(len(G)),k):
            if k:
                N=sp.Matrix([G[i]for i in I]).nullspace()
            else:N=V
            if len(N)>=3:
                for W in it.combinations(N,3):yield W
    rr=random.Random(1461+h)
    for i in range(80):yield tuple(sp.Matrix([rr.randint(-1,1)for j in range(n)])for k in range(3))
def projQ(T,h,W):
    return {k:Q(v)for k,v in project(T,h,W).items()}
def run(held,t0):
    T,d,E=make(held);seen=set();R=[];best=0
    for h in range(3):
      for W in candidates(E,h,d[h]):
        if time.monotonic()-t0>100:break
        M=sp.Matrix.hstack(*W).T;rref=M.rref()[0];sig=(h,tuple(rref))
        if sig in seen or M.rank()!=3:continue
        seen.add(sig)
        F=projQ(T,h,W);d0=d.copy();d0[h]=3
        C=kcols(F,d0,h,1);mx=len(dependencies(C,m.P)[0])
        if mx<=16:continue
        G=[{g:([sum(Q(e)*v for e,v in zip(u,Z[g]))for u in W]if g==h else Z[g])for g in Z}for Z in E]
        G=[Z for Z in G if all(any(v)for v in Z.values())]
        Z=list(cols(G,d0));L=[[kcols(T0,d0,h,1)for T0 in A]for A in Z]
        left=[[v for F0 in P for v in transpose(F0)]for P in L]
        right=[[v for F0 in P for v in F0 if v]for P in L]
        for I in it.product(range(2),repeat=len(L)):
            K=nspace([v for i,x in enumerate(I)if x for v in left[i]],len(C))
            if len(K)<=16:continue
            R0=pivots(v for i,x in enumerate(I)if not x for v in right[i])
            if 21-len(R0)<=16:continue
            V=[]
            for U in K:
                V0={}
                for j,q in U.items():m.add(V0,C[j],q)
                V.append(residue(V0,R0))
            r=len(dependencies(V,m.P)[0]);best=max(best,r)
            if r>=17:
                A=dict(held=held,h=h,source=[list(map(str,z))for z in W],split=I,rank=r,prime=m.P,
                      right_domain=[{j:str(v)for j,v in W0.items()}for W0 in K],
                      left_quotient=[{j:str(v)for j,v in W0.items()}for W0 in R0.values()])
                print('CERT',A,flush=True)
                return dict(held=held,best=best,count=len(seen),cert=A)
    print(held,'count',len(seen),'best',best,flush=True)
    return dict(held=held,best=best,count=len(seen))
def main():
 t0=time.monotonic();R=[]
 for h in (1,0,2):
    A=run(h,t0);R.append(A)
    if 'cert'in A or time.monotonic()-t0>100:break
 with Path('FMM-A1461-quotient-line-three-slice-hybrid-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
