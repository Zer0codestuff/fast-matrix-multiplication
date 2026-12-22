"""Projected affine residual search after three clean pins, with a two-dimensional unknown boundary."""
from pathlib import Path
import itertools as it,json,collections as co,math,time
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots,commutator,koszul
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1453_affine_nuisance_valid_kernel_rank_charges import charge
def make(side):
 _,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 E=json.loads(Path('FMM-A1479-mixed-bridge-subspace-result.json').read_text());K=json.loads(Path('FMM-A1480-protected-rankone-slices-result.json').read_text())
 W={15:Q(1),20:Q(1)};X=tensor(F for j in (range(7)if side==0 else range(7,14))for F in M[j]);Z,d=compact(X);P=marginal_pivots(X);C=[]
 V=[{int(k):Q(q)for k,q in E[side]['part'][h].items()}for h in range(3)]
 H=[sp.Matrix([[W.get(j,0)for j in P[h]],[V[h].get(j,0)for j in P[h]]])for h in range(3)]
 Z={t:sp.Rational(v)for t,v in Z.items()};P0=[None]*3;F=[]
 for p0 in K[side]['clean']:
    h=p0['h'];G={int(g):sp.Matrix([sp.Rational(u.get(str(j),0))for j in range(7)])for g,u in p0['vectors'].items()}
    assert not any(H[h]*G[h]);W0=G[h].T
    P0[h]=list(sp.Matrix.hstack(*W0.nullspace()).T.rref()[1])
    c,u=W0.gauss_jordan_solve(sp.Matrix([1]));c=c.subs(dict.fromkeys(u,0));H0={**G,h:c}
    m.add(Z,{t:sp.prod(H0[g][t[g]]for g in range(3))for t in it.product(*(range(7)for _ in range(3)))if all(H0[g][t[g]]for g in range(3))},-1)
    F.append((h,{g:V0 for g,V0 in G.items()if g!=h}))
 for h,I in enumerate(P0):Z=project(Z,h,[sp.eye(7)[:,i]for i in I])
 F=[(h,{g:sp.Matrix([v[i]for i in P0[g]])for g,v in A.items()})for h,A in F]
 B=[[sp.Matrix([H[h][j,i]for i in P0[h]])for j in range(2)]for h in range(3)]
 return Z,F,B
def ranklo(T):
    U,d=compact({t:Q(v)for t,v in T.items()});r,c=commutator(U,d,8)
    r=max([r,*(koszul(U,d,g,p)[0]for g in range(3)for p in range(1,d[g]))])
    return d,r
def main():
 R=[]
 for side in range(2):
    T,F,B=make(side);N0=[6]*3;Z=[];best=0
    for b0 in range(3):
      for w in it.product(*(sorted(A)for h,A in F)):
        P=[]
        for h in range(3):
            C=[A[h]for g,(j,A)in zip(w,F)if g==h]
            if h==b0:C=[*C,*B[h]]
            P.append(sp.Matrix.hstack(*C).T.nullspace()if C else None)
        Z0=T.copy()
        for h,V in enumerate(P):
            if V is not None:Z0=project(Z0,h,V)
        d,r=ranklo(Z0)
        if r>best:best=r;print(side,'best projected',r,d,'kill boundary',b0,'nuisance',w,flush=True)
        Z.append(dict(bound=b0,assign=w,shape=d,lb=r))
    R.append(dict(side=side,projected_best=best,trials=Z))
 with Path('FMM-A1484-two-bridge-after-protected-pins-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
