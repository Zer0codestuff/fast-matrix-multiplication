"""Solve the affine near-block Koszul rank-drop locus with an exact Schur kernel."""
from pathlib import Path
import itertools as it,json,time
from fractions import Fraction as Q
import sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1823_affine_near_block_koszul_robustness import arrange,decode,rr
def stack(cols,n):
 return sp.Matrix.hstack(*cols)if cols else sp.zeros(n,0)
def residual(M):
 J=[j for j in range(M.cols)if all(not M[i,j].free_symbols for i in range(M.rows))];U=[j for j in range(M.cols)if j not in J]
 C=M[:,J];K=sp.Matrix.hstack(*C.T.nullspace()).T
 R=(K*M[:,U]).applyfunc(sp.expand)
 return C.rank(),R
def minors(A,k,vs):
 U=set()
 for I in it.combinations(range(A.rows),k):
    for J in it.combinations(range(A.cols),k):
       z=A.extract(I,J).det()
       if z:U.add(sp.Poly(z,*vs).monic().as_expr())
 return sorted((z for z in U if z),key=str)
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());R=[]
 for A in E:
    I=A['near'];axis=A['axes'];aa,b=[decode(A[x])for x in ('a','near_b')]
    P=[]
    for h in range(3):
       init=[aa,b][h]if h<2 else None
       U=list(pivots(S[i][axis[h]]for i in I).values());D=[init]if init else []
       for W in U:
          if residue(W,pivots(D)):D.append(W)
       assert len(D)==len(U);P.append(D)
    F=[[coordinate_target(P[h],S[i][axis[h]])for h in range(3)]for i in I]
    t=sp.symbols('v:'+str(len(P[2])));X=[*F,[{0:Q(1)},{0:Q(1)},dict(enumerate(t))]]
    M,d0=arrange(X,2,False);r,W=residual(M);assert r==25
    u,v=sp.symbols('u v')
    from fmm_a1825_near_affine_plane_rank_nine_orbit import absc
    W=W.subs(dict(zip(t,absc(A,u,v))),simultaneous=True)
    t=(u,v)
    G=minors(W,27-r,t)
    if 1 in G:H=['1']
    else:H=[str(z)for z in sp.groebner(G,*t)]
    print(A['exterior'],'residual',W.shape,'minors',len(G),'ideal',H,flush=True)
    R.append(dict(E=A['exterior'],r=r,shape=W.shape,ideal=H,minor_count=len(G),data=[[str(z)for z in L]for L in W.tolist()]))
 with Path('FMM-A1832-near-affine-plane-single-exception-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
