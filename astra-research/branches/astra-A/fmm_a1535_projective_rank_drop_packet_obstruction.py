"""Both cyclic local rank-drop demands cannot come from native packet deletions."""
from pathlib import Path
import itertools as it,json
from fractions import Fraction as Q
import sympy as sp
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1237_portal_native_shears import ray

def main():
    H,S=read('FMM-A1457-full-r153-core-variant-0.json');S=S[-14:]
    T=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());L={i:Q(v)for i,v in T['formula'][0][2]}
    packets=json.loads(Path('FMM-A1464-completion-packet-barrier-and-jacobian-result.json').read_text())['packets']
    def V(x):return sp.SparseMatrix(36,1,{(i,0):sp.Rational(v)for i,v in x.items()})
    L0=V(L);R=[]
    for h in range(3):
        K=[]
        for j,g in enumerate(packets):
            A=sp.Matrix.hstack(*(V(S[i][h])for i in g));r=A.rank()
            if A.row_join(L0).rank()==r:
                K.append((j,g))
        assert len(K)==1 and len(K[0][1])==1
        R.append(K[0][1][0])
    D=[]
    for a,b in it.combinations(range(3),2):
        c=3-a-b;A,B=V(S[R[a]][c]),V(S[R[b]][c]);W=A.row_join(B).row_join(L0)
        assert W.rank()>=2
        # The near L-deletion chart at λ=0 allows literal ray comparison.
        assert A.row_join(B).rank()==2
        D.append(dict(held_pair=[a,b],common=c,slots=[R[a],R[b]],rank_common=2,
                      rank_with_L=W.rank()))
    with Path('FMM-A1535-coupled-native-L-deletion-obstruction-result.json').open('x')as file:json.dump(dict(native_L_slots=R,comparisons=D),file,indent=2)
    print(R,D)
if __name__=='__main__':main()
