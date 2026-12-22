"""When one opposite marginal is deficient, determine the central pencil with no free offsets."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1334_independent_spectral_pin_replay import readtensor,reductions
from fmm_a1383_pair_pin_flattening_kernel_constraints import mat
from fmm_a1240_pole_packet_ranks import commutator
from fractions import Fraction as Q

def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];T=readtensor(H['residual']);S=tables()
 J=json.loads(Path('FMM-A1383-pair-pin-flattening-kernel-constraints-result.json').read_text())
 P=[sp.Matrix([u for u,*v in W])for W in S];N=[W.nullspace()for W in P]
 R=[]
 for C in J['classes']:
    k=C['absent'];A=[i for i in range(6)if i!=k]
    E=[{h:sp.Matrix(S[h][i][0])for h,i in W}for W in J['edges']]
    L=[sp.Matrix([[sp.Rational(z)for z in row]for row in W['space']])for W in C['spaces']]
    O=[]
    for h in range(3):
        W=project(T,h,N[h]);b,c=(h+1)%3,(h+2)%3
        M=[sp.Matrix(9,9,lambda i,j:W.get(tuple({h:a,b:i,c:j}[v]for v in range(3)),0))for a in range(len(N[h]))]
        Is=[i for i in A if h not in E[i]]
        Z=[E[i][b]*E[i][c].T for i in Is]
        if not Z:continue
        for g in (b,c):
            side=lambda U:L[g]*U if g==b else U*L[g].T
            L0=sp.Matrix.hstack(*(sp.Matrix(list(side(U)))for U in Z));r=L0.rank()
            # If no pinned line leaves that deficient marginal these offsets are free.
            if r<len(Z):
                continue
            K=[];Y=[]
            for j,B in enumerate(M):
                try:u,p=L0.gauss_jordan_solve(sp.Matrix(list(side(B))))
                except ValueError:
                    print('inconsistent',k,h,g,flush=True)
                    O.append(dict(h=h,deficient=g,inconsistent=True));break
                assert not p
                V=B-sum((x*A for x,A in zip(u,Z)),sp.zeros(9)); assert not any(side(V))
                K.append(V);Y.append(list(map(str,u)))
            else:
                M0=sp.Matrix.hstack(*K);M1=sp.Matrix.vstack(*K)
                X={(a,i,j):W[i,j]for a,W in enumerate(K)for i,j in it.product(range(9),repeat=2)if W[i,j]}
                D,J0=reductions(X);d=list(map(len,J0));r,com=commutator({t:Q(v)for t,v in D.items()},d,20)
                print('case',k,'axis',h,'def',g,'shape',d,'lb',r,'com',com,flush=True)
                O.append(dict(h=h,deficient=g,shape=d,lb=r,output=Y,old_dim=[M0.rank(),M1.rank()],tensor=[[t,str(v)]for t,v in D.items()]))
    R.append(dict(absent=k,conditions=O))
 with Path('FMM-A1395-deficient-mode-forced-central-pencils-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
