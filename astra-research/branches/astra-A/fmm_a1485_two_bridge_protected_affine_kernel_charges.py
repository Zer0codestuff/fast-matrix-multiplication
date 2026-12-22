"""Charge only guaranteed opposite marginal losses for the 3-pin bridge residual."""
from pathlib import Path
import itertools as it,json,collections as co,time
import sympy as sp
from fmm_a1484_two_bridge_after_protected_pins import make,ranklo
from fmm_a1453_affine_nuisance_valid_kernel_rank_charges import charge
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project

def state(T,F,P):
 R=[]
 for J in F:
    Z={t:sp.prod(J[h][t[h]]for h in range(3))for t in it.product(*(range(len(W))for W in J))if all(J[h][t[h]]for h in range(3))}
    R.append(Z)
 d=[6]*3;T=T.copy()
 for h,A in P:
    T=project(T,h,A);d[h]=len(A)
    R=[project(X,h,A)for X in R]
 return T,d,[],[X for X in R if X]
def main():
 R=[];tt=time.monotonic()
 for side in range(2):
    if time.monotonic()-tt>110:break
    T,F,B=make(side);Z=[];best=0
    N=list(it.product(*B))
    for h,A in F:
        for i in range(6):N.append(tuple(A[g]if g!=h else sp.eye(6)[:,i]for g in range(3)))
    for b0 in range(3):
      for w in it.product(*(sorted(A)for h,A in F)):
        if time.monotonic()-tt>110:break
        P=[]
        for h in range(3):
            C=[A[h]for g,(j,A)in zip(w,F)if g==h]
            if h==b0:C=[*C,*B[h]]
            if C:P.append((h,sp.Matrix.hstack(*C).T.nullspace()))
        dat={}
        for n in range(len(P)+1):
            for J in it.combinations(range(len(P)),n):dat[J]=state(T,N,[P[k]for k in J])
        V=dat[tuple(range(len(P)))];assert not V[3]
        d,r=ranklo(V[0]);Q={}
        for I in it.permutations(range(len(P))):
            L=();C0=[]
            for j in I:
                N0=tuple(sorted((*L,j)));h=P[j][0]
                if (L,j)not in Q:Q[L,j]=[charge(dat[L],dat[N0],h,g)for g in range(3)if g!=h]
                C0.append([h,Q[L,j]]);L=N0
            c=r+sum(max(y)for h,y in C0)
            if c>best:
                best=c;print(side,'best projected+charges',r,c,d,b0,w,C0,flush=True)
                Z.append(dict(bound=b0,assign=w,shape=d,lb=r,gain=c-r,charges=C0))
            if c>=7:break
        if best>=7:break
      if best>=7:break
    R.append(dict(side=side,best=best,certificates=Z))
 with Path('FMM-A1485-two-bridge-protected-kernel-charges-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
