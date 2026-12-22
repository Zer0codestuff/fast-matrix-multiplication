"""Look for a true sector-swap stabilizer and identify rank-nine quotients."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fractions import Fraction as Q
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1245_portal_jet_rank_cleanup import tensor
def mat(V,n):return sp.Matrix([V.get(i,0)for i in range(n)])
def rays(U,V,n):
 Q=[]
 for x,y in zip(U,V):
    j=min(y)
    for k in range(n):
       if k==j:continue
       Q.append([(int(i==k)*y[j]-int(i==j)*y.get(k,0))*x.get(t,0)for i in range(n)for t in range(n)])
 P=sp.Matrix(Q).nullspace()
 return [sp.Matrix(n,n,list(W))for W in P]
def pick(P,r):
 if not P:return
 for W in [*P,*(sum((r.randrange(-2,3)*M for M in P),sp.zeros(P[0].rows))for _ in range(10))]:
    if W.det():yield W
def invariants(V,n):
 return {(I):sp.Matrix.hstack(*(mat(V[j],n)for j in I)).rank()for s in (2,3,4)for I in it.combinations(range(5),s)}
def compatible(F,G):
 d=[4,3,4];A=[invariants([U[h]for U in F],d[h])for h in range(3)];B=[invariants([U[h]for U in G],d[h])for h in range(3)]
 R=[]
 for P in it.permutations(range(5)):
    if all(B[h][tuple(sorted(P[i]for i in I))]==r for h in range(3)for I,r in A[h].items()):R.append(P)
 return R
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text())
 W=json.loads(Path('FMM-A1788-independent-six-two-anchor-checks-result.json').read_text())['forms']
 R=[];rr=random.Random(1848)
 for j in (0,3):
    A=E[j];B=W[j];I=A['near'];axis=A['axes'];aa={i:Q(q)for i,q in A['a']};b0={i:Q(q)for i,q in enumerate(B['within_a'])if Q(q)}
    C=list(pivots(S[i][axis[2]]for i in I).values());D=[]
    for J in (I[:5],I[5:]):
       P=[list(pivots(S[i][h]for i in J).values())for h in axis];P[-1]=C
       F=[[coordinate_target(P[h],S[i][z])for h,z in enumerate(axis)]for i in J]
       D.append((P,F))
    (P0,F),(P1,G)=D
    pairs=compatible(F,G);reverse=compatible(G,F);print(A['exterior'],'permutations',len(pairs),len(reverse),flush=True)
    stats={};wins=[]
    for x,y in it.product(pairs,reverse):
       H=[G[i]for i in x];V=[F[i]for i in y]
       X=rays([U[2]for U in F+G],[U[2]for U in H+V],4)
       for c in pick(X,rr):
          stats['third']=stats.get('third',0)+1
          X0=coordinate_target(P0[0],aa);Y0=coordinate_target(P1[0],b0)
          if X0 is None:
             A0=coordinate_target(P1[0],aa);B0=coordinate_target(P0[0],b0)
          else:A0=X0;B0=Y0
          W0=[]
          for U,Z,l in ((F,H,0),(G,V,1)):
             a=rays([W[0]for W in U],[W[0]for W in Z],4);b=rays([W[1]for W in U],[W[1]for W in Z],3)
             R0=[]
             for P,Q0 in it.product(pick(a,rr),pick(b,rr)):
                if l==(0 if X0 is not None else 1):
                   d=P*mat(A0,4);f=mat(B0,4)
                   if sp.Matrix.hstack(d,f).rank()!=1:continue
                W1=[]
                for U0 in U:
                   W1.append([{i:Q(z)for i,z in enumerate(M*mat(U1,M.rows))if z}for M,U1 in zip((P,Q0,c),U0)])
                T0,T1=tensor(W1),tensor(Z)
                if T0.keys()!=T1.keys():continue
                q=next(iter(T0));s=T1[q]/T0[q]
                if not s or any(T1[k]!=s*z for k,z in T0.items()):continue
                R0.append((P*s,Q0))
                break
             W0.append(R0)
          if all(W0):
             hit=dict(permutation=x,reverse=y,C=[[str(z)for z in R0]for R0 in c.tolist()],AB=[[[[str(z)for z in l]for l in M.tolist()]for M in P]for [P] in W0])
             wins.append(hit);print('exact sector swap',A['exterior'],hit,flush=True);break
       if wins:break
    print(A['exterior'],stats,'hits',len(wins),flush=True)
    R.append(dict(E=A['exterior'],stats=stats,wins=wins))
 with Path('FMM-A1848-reciprocal-discrete-stabilizer-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
