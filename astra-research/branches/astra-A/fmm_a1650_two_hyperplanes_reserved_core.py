"""Exact simultaneous rank-one reservation on the two-hyperplane intersection."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def main():
 H=exact()
 _,S=read('FMM-A1457-full-r153-core-variant-0.json');R=S[-14:]
 A=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());L=dict(A['formula'][0][2]);P=marginal_pivots(tensor(R));U=[]
 for h in range(3):
    v=sp.Matrix([sp.Rational(L.get(i,0))for i in P[h]])
    if h==2:v=-v
    k=next(k for k,u in enumerate(v)if u)
    B=sp.Matrix.hstack(*(sp.eye(9)[:,j]for j in range(9)if j!=k),v)
    U.append(B.inv()*sp.Matrix(9,14,lambda i,j:sp.Rational(R[j][h].get(P[h][i],0))))
 Y=[]
 E=json.loads(Path('FMM-A1648-third-quotient-native-rank10-rays.json').read_text())
 for J,E in zip(json.loads(Path('FMM-A1647-independent-double-ray-bilinear-replay.json').read_text()),E):
    h,m=J['h'],J['mode'];other=3-h-m;ax=[m,h,other];assert (h,m)==(E['h'],E['m'])
    M=[sp.Matrix(9,8,lambda i,j:H.get(tuple((idx,i,j)[ax.index(t)]for t in range(3)),0))for idx in range(8)]
    def co(u):return sum((a*m for a,m in zip(u,M)),sp.zeros(9,8))
    F=sp.Matrix(J['forms']);v=[co(r)for r in F.tolist()];assert all(A.rank()==1 for A in v)
    cs=sp.Matrix.hstack(*(A.columnspace()[0]for A in v));rs=sp.Matrix.vstack(*(A.rowspace()[0]for A in v))
    assert cs.rank()==rs.rank()==2
    P0=sp.Matrix.hstack(*cs.T.nullspace()).T;P1=sp.Matrix.hstack(*F.nullspace())
    alive=[];terms=[]
    for j in range(14):
      X=U[m][:8,j];Z=U[other][:8,j];W=P0*U[h][:,j]
      if all(map(any,(X,Z,W))):
        assert not any(F*X)
        alive.append(j)
        X=P1.gauss_jordan_solve(X)[0]
        terms.append([X,W,Z])
    D=sp.Matrix(list(map(sp.Rational,E['rays'][0]['ray'])));den=P1.gauss_jordan_solve(D)[0]
    support=[(i,j,k,sum((a[i]*b[j]*c[k]for a,b,c in terms)))for i,j,k in it.product(range(6),range(7),range(8))]
    T=[(i,j,k,str(v))for i,j,k,v in support if v]
    print(h,m,'alive',alive,'native ray',list(den),'tensor',len(T),flush=True)
    Y.append(dict(h=h,m=m,axes=ax,rank1column=fmt(cs),rank1row=fmt(rs),ray_basis=fmt(P1),held_projection=fmt(P0),native_ray=fmt(den),
                  surviving_native_slots=alive,terms=[[fmt(x)for x in t]for t in terms],tensor=T))
 with Path('FMM-A1650-two-hyperplanes-reserved-core.json').open('x')as file:json.dump(Y,file,indent=2)
if __name__=='__main__':main()
