"""Remove clean selected slices exactly and screen the much smaller affine completion tasks."""
from pathlib import Path
import itertools as it,json,collections as co,math
from fractions import Fraction as Q
import sympy as sp
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1334_independent_spectral_pin_replay import readtensor,reductions
from fmm_a1240_pole_packet_ranks import commutator,koszul
from fmm_a1383_pair_pin_flattening_kernel_constraints import mat,kernel

def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())
 D=json.loads(Path('FMM-A1413-clean-slice-catalogue-new-cores-result.json').read_text());R=[]
 for A in D:
    ci=A['idx'];H0=next(x for x in H if x['idx']==ci)
    T=readtensor(H0['residual']);d=H0['shape'];n=len(H0['indices'])-len(H0['pins']);N=n-1-len(A['clean'])
    F=[]
    for z in A['clean']:
        h=z['contraction'];Q0=[sp.Matrix([sp.Rational(z['vectors'][str(g)].get(str(i),0))for i in range(d[g])])for g in range(3)]
        F.append((h,Q0))
    V=dict(T);P=[[]for _ in range(3)];G=[];S=[]
    for h in range(3):
        J=[x for g,x in F if g==h];Q0=sp.Matrix.hstack(*(A[h]for A in J)).T if J else sp.zeros(0,d[h]);assert Q0.rank()==len(J)
        G.append(Q0)
        K=Q0.nullspace();d0=list(sp.Matrix.hstack(*K).T.rref()[1]);S.append(d0)
        C=Q0.gauss_jordan_solve(sp.eye(len(J)))if J else (sp.zeros(d[h],0),sp.zeros(0))
        M0=C[0].subs(dict.fromkeys(C[1],0))
        for i,A0 in enumerate(J):
            v=list(A0);v[h]=M0[:,i]
            P[h].append(v)
            for t in it.product(*(list(i for i,z in enumerate(a)if z)for a in v)):
                z=V.get(t,0)-sp.prod(v[g][t[g]]for g in range(3))
                if z:V[t]=z
                else:V.pop(t,None)
    assert all(not project(V,h,[g[i,:].T for i in range(g.rows)])for h,g in enumerate(G))
    # Verify cleaner cross-orthogonality; project fixed representative and pin rays into the clean kernel.
    for h,A0 in F:
        for j in range(3):
            if j!=h:assert not any(G[j]*A0[j])
    U=dict(V)
    for h,J in enumerate(S):U=project(U,h,[sp.eye(d[h])[:,i]for i in J])
    e=list(map(len,S));L=[{g:sp.Matrix([V0[g][j]for j in S[g]])for g in range(3)if g!=h}for h,V0 in F]
    C=[]
    for h in range(3):
        b,c=(h+1)%3,(h+2)%3
        W=[]
        for B0 in L:
            if h not in B0:W.append(mat(B0[b]*B0[c].T))
            elif b in B0:W.extend(mat(B0[b]*sp.eye(e[c])[j,:])for j in range(e[c]))
            else:W.extend(mat(sp.eye(e[b])[:,j]*B0[c].T)for j in range(e[b]))
        B=[sp.zeros(e[b],e[c])for _ in range(e[h])]
        for t,z in U.items():B[t[h]][t[b],t[c]]=z
        D0=kernel(W,[mat(M)for M in B],e[h]);low=e[h]-len(D0)
        C.append(dict(mode=h,fixed_flatten_lower=low,preimage=[list(map(str,v))for v in D0]))
    Q0=[sp.Matrix([list(A0[h])for A0 in L if h in A0])for h in range(3)]
    P0=[]
    for i0,j in it.combinations(range(3),2):
        N0=project(project(U,i0,Q0[i0].nullspace()),j,Q0[j].nullspace());W,J0=reductions(N0);d0=list(map(len,J0));r=max(d0)
        if min(d0)>1:
            T0={t:Q(v)for t,v in W.items()};r=max(r,commutator(T0,d0,N+1)[0])
            for h in range(3):
                for p in (1,2,3):
                    if p<d0[h]and math.comb(d0[h],p)*d0[(h+1)%3]<2500:r=max(r,koszul(T0,d0,h,p)[0])
        P0.append(dict(modes=[i0,j],shape=d0,lower=r))
    print(ci,'pairs',len(F),'allowance',N,'remaining shape',e,'fixed flatten',[q['fixed_flatten_lower']for q in C],'double quotients',P0,flush=True)
    R.append(dict(idx=ci,clean=len(F),allowance=N,shape=e,projections=S,solver_contractions=[[[str(z)for z in row]for row in W.tolist()]for W in G],
                  tensor=[[k,str(z)]for k,z in U.items()],pin_vectors=[{g:[str(z)for z in v]for g,v in A.items()}for A in L],kernel=C,double=P0))
 with Path('FMM-A1415-clean-slices-reduce-two-plus-cores-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
