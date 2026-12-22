"""Rank-four characterization of a five-product sector on the admissible plane."""
from pathlib import Path
import itertools as it,json
from fractions import Fraction as Q
import sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
def outer(S,h,d,x):
 a,b=(h+1)%3,(h+2)%3;M=sp.zeros(d[a],d[b])
 for F in S:
    w=sum(x[j]*v for j,v in F[h].items())
    for i,u in F[a].items():
       for j,v in F[b].items():M[i,j]+=w*u*v
 return M
def chart(M,x,uv):
 N=[sp.expand(M.extract(I,J).det())for I in it.combinations(range(M.rows),2)for J in it.combinations(range(M.cols),2)]
 G=[]
 for j in range(len(x)):
    q=dict(zip(x[:j+1],[0]*j+[1]));V=sp.groebner([u.subs(q)for u in N],*x[j+1:],*uv)
    G.append(list(map(str,V)))
 return G
def normal(first,X,S):
 I=X['near'];axis=X['axes'];aa,b=[decode(X[x])for x in ('a','near_b')]
 I0=(I[:5] if not residue(aa,pivots(S[i][axis[0]]for i in I[:5]))else I[5:])
 P=[list(pivots(S[i][h]for i in I0).values())for h in axis];PB=list(pivots(S[i][axis[2]]for i in I).values())
 F=[[coordinate_target(P[j],S[i][h])for j,h in enumerate(axis)]for i in I0]
 u,v=sp.symbols('u v');z=[1,u,v,0]if first else [u,-1,u,v]
 C={}
 for j,W in enumerate(PB):
    E=coordinate_target(P[2],W)
    for k,q in E.items():C[k]=C.get(k,0)+z[j]*q
 F.append([coordinate_target(P[0],aa),coordinate_target(P[1],b),C])
 return F,(u,v),I0
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());R=[]
 for j in (0,3):
    X=E[j];F,uv,I=normal(j==0,X,S)
    x=sp.symbols('x:4');Y=outer(F,0,[4,3,4],x);Q0=outer(F,2,[4,3,4],x)
    G=chart(Y,x,uv);Q1=chart(Q0,x,uv)
    print(X['exterior'],'A slice',Y,flush=True)
    for t,P in zip(x,G):print(' ',t,P,flush=True)
    print('C slice',Q0,flush=True)
    for t,P in zip(x,Q1):print(' ',t,P,flush=True)
    R.append(dict(E=X['exterior'],chart=I,A_matrix=[[str(z)for z in R0]for R0 in Y.tolist()],A_loci=G,C_matrix=[[str(z)for z in R0]for R0 in Q0.tolist()],C_loci=Q1))
 with Path('FMM-A1828-five-product-sector-affine-rank-four-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
