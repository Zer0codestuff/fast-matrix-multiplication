"""Actual native decompositions on further rays, not only necessary hyperplanes."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
from fmm_a1527_exact_completion_coordinates import exact
def main():
 _,S=read('FMM-A1457-full-r153-core-variant-0.json');R=S[-14:]
 A=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());L=dict(A['formula'][0][2]);P=marginal_pivots(tensor(R));U=[]
 for h in range(3):
    v=sp.Matrix([sp.Rational(L.get(i,0))for i in P[h]])
    if h==2:v=-v
    k=next(k for k,u in enumerate(v)if u)
    B=sp.Matrix.hstack(*(sp.eye(9)[:,j]for j in range(9)if j!=k),v)
    U.append(B.inv()*sp.Matrix(9,14,lambda i,j:sp.Rational(R[j][h].get(P[h][i],0))))
 Y=[]
 for J in json.loads(Path('FMM-A1647-independent-double-ray-bilinear-replay.json').read_text()):
    h,m=J['h'],J['mode'];other=3-h-m;F=sp.Matrix(J['forms'])
    C=[j for j in range(14)if any(U[m][i,j]for i in range(8))and any(U[other][i,j]for i in range(8))]
    assert len(C)==12
    D=co.defaultdict(list)
    for j in C:
       x=U[m][:8,j];y=next(v for v in x if v)
       D[tuple(x/y)].append(j)
    T=[]
    for x,slots in D.items():
       if len(slots)<2:continue
       v=sp.Matrix(x);Q=F*v;assert 0 in Q
       T.append(dict(ray=list(map(str,x)),kills=slots,width=12-len(slots),forms=list(map(str,Q))))
    print(h,m,T)
    Y.append(dict(h=h,m=m,rays=T))
 with Path('FMM-A1648-third-quotient-native-rank10-rays.json').open('x')as file:json.dump(Y,file,indent=2)
if __name__=='__main__':main()
