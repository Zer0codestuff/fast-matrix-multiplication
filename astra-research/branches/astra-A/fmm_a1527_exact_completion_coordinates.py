"""Generate exact A1463 coefficients with L at e8 and s at e9."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots

def exact():
    _,S=read('FMM-A1457-full-r153-core-variant-0.json');R=S[-14:]
    H=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());L=dict(H['formula'][0][2]);P=marginal_pivots(tensor(R))
    U=[]
    for h in range(3):
        v=sp.Matrix([sp.Rational(L.get(i,0))for i in P[h]])
        if h==2:v=-v
        k=next(k for k,u in enumerate(v)if u)
        F=sp.Matrix.hstack(*(sp.eye(9)[:,j]for j in range(9)if j!=k),v).inv()
        X=F*sp.Matrix(9,14,lambda i,j:sp.Rational(R[j][h].get(P[h][i],0)))
        U.append([{i:X[i,j]for i in range(9)if X[i,j]}for j in range(14)])
    T=tensor(zip(*U));T[9,9,9]=sp.Integer(1)
    return {p:sp.Rational(z)for p,z in T.items()}
if __name__=='__main__':
    T=exact();print(len(T),sorted(set(T.values())))
