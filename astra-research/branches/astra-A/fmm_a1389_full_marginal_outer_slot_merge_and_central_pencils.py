"""Verify outer merges in the saturated cases; display the remaining aligned completion pencil."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1334_independent_spectral_pin_replay import readtensor

def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];T=readtensor(H['residual']);S=tables()
 J=json.loads(Path('FMM-A1383-pair-pin-flattening-kernel-constraints-result.json').read_text())
 I=[[h,i]for W in J['edges']for h,i in W]
 E=[{h:sp.Matrix(S[h][i][0])for h,i in W}for W in J['edges']]
 P=[sp.Matrix([u for u,*v in W])for W in S];N=[W.nullspace()for W in P];F=[];A0=None;cert=[]
 for D in J['classes']:
    k=D['absent']
    A=[i for i in range(6)if i!=k]
    Q=[sp.Matrix([[sp.Rational(z)for z in row]for row in W['space']])for W in D['spaces']]
    L=[];R=[]
    for h in range(3):
        L0=(P[h]*Q[h].T).nullspace();L.append([Q[h].T*v for v in L0]);R.append(len(L0))
    V=[]
    for h in range(3):
        for g in range(3):
            if h!=g:assert not project(project(T,h,L[h]),g,N[g])
        b,c=(h+1)%3,(h+2)%3
        I0=[i for i in A if h not in E[i]]
        Z=[E[i][b]*E[i][c].T for i in I0]
        M=sp.Matrix.hstack(*(sp.Matrix(list(V))for V in Z))
        assert sp.Matrix.hstack(*(E[i][b]for i in I0)).rank()==len(I0)
        assert sp.Matrix.hstack(*(E[i][c]for i in I0)).rank()==len(I0)
        W=project(T,h,L[h]);U=[]
        for j in range(len(L[h])):
            X=sp.Matrix(9,9,lambda i,k:W.get(tuple({h:j,b:i,c:k}[a]for a in range(3)),0))
            C,p=M.gauss_jordan_solve(sp.Matrix(list(X)));assert not p
            U.append(list(C))
        V.append(dict(h=h,dyad_slots=I0,outer_eval=[[str(z)for z in v]for v in U],dim_L=len(Q[h].tolist()),dim_outer=len(L[h])))
    cert.append(dict(absent=k,modes=V))
    if k==-1:A0=L
 with Path('FMM-A1389-outer-slot-merge-result.json').open('x')as file:json.dump(cert,file)
 # Build a fixed representative modulo the six free edges in the aligned 7x7x7 residual.
 W=T.copy();seed=[]
 for i,P0 in enumerate(E):
    h=next(h for h in range(3)if h not in P0)
    Z=cert[0]['modes'][h];j=Z['dyad_slots'].index(i)
    V=sp.Matrix([list(w)for w in A0[h]])
    a,p=V.gauss_jordan_solve(sp.Matrix([sp.Rational(row[j])for row in Z['outer_eval']]))
    a=a.subs(dict.fromkeys(p,0));A=dict(P0);A[h]=a;seed.append([list(map(str,A[j]))for j in range(3)])
    for t in it.product(range(9),repeat=3):
        z=W.get(t,0)-sp.prod(A[j][t[j]]for j in range(3))
        if z:W[t]=z
        else:W.pop(t,None)
 assert all(not project(W,h,A0[h])for h in range(3))
 J0=[]
 for h in range(3):
    K=sp.Matrix([list(w)for w in A0[h]]).nullspace()
    V=sp.Matrix.hstack(*K);P0=list(V.T.rref()[1]);J0.append(P0)
    W=project(W,h,[sp.eye(9)[:,i]for i in P0])
 R=[]
 for h in range(3):
    b,c=(h+1)%3,(h+2)%3
    pinned=[[[A[i]for i in J0[g]]for g,A in E0.items()]for E0 in E]
    P0=[sp.Matrix([A[h][i]for i in J0[h]])for A in E if h in A]
    V=sp.Matrix.hstack(*P0).T.nullspace();assert len(V)==3
    W0=project(W,h,V)
    M=[sp.Matrix(7,7,lambda i,j:W0.get(tuple({h:k,b:i,c:j}[g]for g in range(3)),0))for k in range(3)]
    Y=[sp.Matrix([A[b][i]for i in J0[b]])*sp.Matrix([A[c][i]for i in J0[c]]).T for A in E if h not in A]
    v=sp.symbols('x:3');q=sp.symbols('y:2')
    B0=sum((x*A for x,A in zip(v,M)),sp.zeros(7))
    B0+=sum((x*A for x,A in zip(q,Y)),sp.zeros(7))
    D=sp.factor(B0.det(method='domain-ge'))
    print(h,'det with independent offsets',D,flush=True)
    pack=lambda Q:[[[i,j,str(A[i,j])]for i,j in it.product(range(A.rows),range(A.cols))if A[i,j]]for A in Q]
    R.append(dict(h=h,det=str(D),matrices=pack(M),offset_directions=pack(Y)))
 with Path('FMM-A1389-aligned-seven-core-central-pencils-result.json').open('x')as file:
    json.dump(dict(rep=[[t,str(z)]for t,z in W.items()],pivots=J0,seed=seed,central=R),file,indent=2)
if __name__=='__main__':main()
