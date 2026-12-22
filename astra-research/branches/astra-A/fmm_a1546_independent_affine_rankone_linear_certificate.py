"""Determine whether each affine rank-one chart is already closed by linear combinations of minors."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots

def main():
    H,S=read('FMM-A1457-full-r153-core-variant-0.json');R=S[-14:];P=marginal_pivots(tensor(R));K=[]
    for h,z in enumerate([11,9,10]):
        a,b=(h+1)%3,(h+2)%3
        M=[sp.Matrix([sp.Rational(v[a].get(p,0))for p in P[a]])*sp.Matrix([sp.Rational(v[b].get(p,0))for p in P[b]]).T for v in R]
        A=[M[z],*(V for j,V in enumerate(M)if j!=z)];mon=list(it.combinations_with_replacement(range(14),2));I={u:j for j,u in enumerate(mon)}
        V={}
        for i,j in it.product(it.combinations(range(9),2),repeat=2):
            c={k:(B[i[0],j[0]],B[i[0],j[1]],B[i[1],j[0]],B[i[1],j[1]])for k,B in enumerate(A)}
            W=co.defaultdict(lambda:sp.Integer(0))
            for k,l in it.product(range(14),repeat=2):
                U,Z=c[k],c[l];t=U[0]*Z[3]-U[1]*Z[2]
                if t:W[I[tuple(sorted((k,l)))]]+=t
            W={k:v for k,v in W.items()if v}
            if W:V[i,j]=W
        D=sp.SparseMatrix(len(mon),len(V),{(i,j):v for j,B in enumerate(V.values())for i,v in B.items()});r=D.to_DM().rank()
        E=sp.eye(len(mon))[:,[I[0,j]for j in range(1,14)]]
        G=D.row_join(E).to_DM().rank()
        R0=dict(axis=h,n_minors=len(V),span=r,span_plus_linears=G,linear_certificate=G==r)
        K.append(R0);print(R0,flush=True)
    with Path('FMM-A1546-independently-affine-quotient-span-rankone-result.json').open('x')as file:json.dump(K,file,indent=2)
if __name__=='__main__':main()
