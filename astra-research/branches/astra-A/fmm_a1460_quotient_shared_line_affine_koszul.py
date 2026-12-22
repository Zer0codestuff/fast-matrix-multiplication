"""Finite exact hybrid Koszul search for the opposite one-line quotient of the rank14 core."""
from pathlib import Path
import itertools as it,json,collections as co,math,time
from fractions import Fraction as Q
import sympy as sp
from fmm_a1432_independent_affine_wire_equivalence_replay import data,left_data,draw
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1238_portal_parallel_exact_rebase import dependencies
import fmm_a1237_portal_native_shears as m
from fmm_a1240_pole_packet_ranks import marginal_pivots

def make(held):
 H=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text())
 D=next(a for a in json.loads(Path('FMM-A1426-dense-rankone-scalar-block-peeling-result.json').read_text())if a['idx']==1)
 U=data(D['tensor']);E,C=left_data(U)
 X=data(H['core_physical']);P=marginal_pivots({t:Q(v)for t,v in X.items()})
 I=[dict((j,i)for i,j in enumerate(W))for W in P];V={tuple(I[h][t[h]]for h in range(3)):z for t,z in X.items()if all(t[h]in I[h]for h in range(3))}
 # Recovery indexing differs from old A1432 compact ordering. Use its physical coordinate history.
 S=m.evaluation(m.A['base']);F=json.loads(Path('FMM-A1435-disjoint-marginal-losses-final-core-result.json').read_text())
 from fmm_a1245_portal_jet_rank_cleanup import tensor
 P=marginal_pivots(tensor([S[i]for i in F['small']]))
 for q in D['pins']:P=[[P[h][i]for i in W]for h,W in enumerate(q['projection'])]
 I=[dict((j,i)for i,j in enumerate(W))for W in P]
 assert {tuple(I[h][t[h]]for h in range(3)):z for t,z in X.items()if all(t[h]in I[h]for h in range(3))}==U
 L0=dict(H['formula'][0][2]);L=sp.Matrix([sp.Rational(L0.get(i,0))for i in P[held]])
 B=sp.Matrix.hstack(*L.T.nullspace()).T
 T=project(U,held,[B[i,:].T for i in range(B.rows)]);d=[9]*3;d[held]=8
 F=[];G=[]
 for A,v in zip(E,C):
    h=next(h for h in range(3)if h not in A);A=dict(A)
    if h==held:
        if v.dot(L):continue
        x,p=B.T.gauss_jordan_solve(v);assert not p;v=x
    else:A[held]=B*A[held]
    assert all(any(w)for w in A.values())
    F.append(A);G.append(v)
 assert len(F)==5
 axis=[]
 for h in range(3):
    K=[i for i,A in enumerate(F)if h not in A]
    W=sp.Matrix.hstack(*(G[i]for i in K)).T
    P=[j for j in sp.Matrix.hstack(*W.nullspace()).T.rref()[1]]
    axis.append(P)
    for i,A in enumerate(F):
        if h in A:assert not any(W*A[h])
    I,params=W.gauss_jordan_solve(sp.eye(len(K)));I=I.subs(dict.fromkeys(params,0))
    for j,it0 in enumerate(K):
        Z={**F[it0],h:I[:,j]}
        for t in it.product(*(range(d[g])for g in range(3))):
            a=sp.prod(Z[g][t[g]]for g in range(3))
            if a:m.add(T,{t:a},-1)
 for h,G0 in enumerate(axis):
    T=project(T,h,[sp.eye(d[h])[:,i]for i in G0])
 F=[{h:[Q(v[i])for i in axis[h]]for h,v in A.items()}for A in F]
 return {t:Q(z)for t,z in T.items()},list(map(len,axis)),F

def kcols(T,d,h,p):
    a,b=(h+1)%3,(h+2)%3;n=d[h];D=co.defaultdict(list)
    for t,v in T.items():D[t[a]].append((t[h],t[b],v))
    I={w:i for i,w in enumerate(it.combinations(range(n),p+1))}
    R=[]
    for w in it.combinations(range(n),p):
        for j in range(d[a]):
            U={}
            for i,z,v in D[j]:
                if i not in w:m.add(U,{I[tuple(sorted((*w,i)))]*d[b]+z:(-1)**sum(t>i for t in w)*v},1)
            R.append(U)
    return R
def transpose(V):
    R=co.defaultdict(dict)
    for j,C in enumerate(V):
        for i,v in C.items():R[i][j]=v
    return list(R.values())
def cols(N,d):
    for A in N:
        h=next(h for h in range(3)if h not in A)
        yield [{t:Q(1)*A[(h+1)%3][t[(h+1)%3]]*A[(h+2)%3][t[(h+2)%3]] for t in it.product(*(range(d[g])for g in range(3))) if t[h]==j and A[(h+1)%3][t[(h+1)%3]] and A[(h+2)%3][t[(h+2)%3]]}for j in range(d[h])]

def nspace(E,n):
    if not E:return [{i:Q(1)}for i in range(n)]
    D=sp.SparseMatrix(len(E),n,{(i,j):sp.Rational(v)for i,W in enumerate(E)for j,v in W.items()})
    F=D.to_DM().nullspace().to_Matrix()
    return [{j:Q(F[i,j])for j in range(F.cols)if F[i,j]}for i in range(F.rows)]
def main():
 t0=time.monotonic();R=[];best=0
 for held in (1,0,2):
    T,d,E=make(held);S=list(cols(E,d))
    print('quotient held',held,'residual',d,flush=True)
    for p,h in it.product((2,3,1,4,0),(0,1,2)):
        if time.monotonic()-t0>110:break
        if p>=d[h]:continue
        C=kcols(T,d,h,p);N0=[[kcols(T0,d,h,p)for T0 in A]for A in S]
        N1=[[W for A in V for W in transpose(A)]for V in N0]
        N2=[[W for A in V for W in A if W]for V in N0]
        den=math.comb(d[h]-1,p);mx=0;ok=None
        for I in it.product(range(2),repeat=len(E)):
            K=nspace([W for q,v in enumerate(I)if v for W in N1[q]],len(C))
            if len(K)<=8*den:continue
            F=pivots(W for i,v in enumerate(I)if not v for W in N2[i])
            if math.comb(d[h],p+1)*d[(h+2)%3]-len(F)<=8*den:continue
            Q0=[]
            for B in K:
                V={}
                for j,q in B.items():m.add(V,C[j],q)
                Q0.append(residue(V,F))
            rr=len(dependencies(Q0,m.P)[0]);mx=max(mx,rr)
            if rr>8*den:ok=I;break
        best=max(best,(mx+den-1)//den)
        print(held,h,p,'remaining bound', (mx+den-1)//den,'rank',mx,'needs',8*den+1,'certificate',ok,flush=True)
        R.append(dict(held=held,h=h,p=p,rank=mx,div=den,one_choice=ok))
        if ok:break
    if ok or time.monotonic()-t0>110:break
 with Path('FMM-A1460-quotient-shared-line-affine-koszul-result.json').open('x')as file:json.dump(dict(best=best,checks=R),file,indent=2)
if __name__=='__main__':main()
