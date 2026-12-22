"""One-offset central pencil and maximal simultaneous image ranks in every five-pin class."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1386_central_cycle_box_cover_all_marginals_full import setup
from fmm_a1334_independent_spectral_pin_replay import readtensor
from fmm_a1343_projector_multientry_unit_combinations import reduce

def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];T=readtensor(H['residual']);S=tables()
 J=json.loads(Path('FMM-A1383-pair-pin-flattening-kernel-constraints-result.json').read_text())
 E=[{h:sp.Matrix(S[h][i][0])for h,i in W}for W in J['edges']]
 V,D=setup();x=sp.symbols('x:3');y=sp.symbols('y:3');R=[]
 for k,A in enumerate(E):
    h=next(h for h in range(3)if h not in A);b,c=(h+1)%3,(h+2)%3
    Q0=[B for i,B in enumerate(E)if h not in B and i!=k];assert len(Q0)==1;B=Q0[0]
    Z=B[b]*B[c].T
    W=project(T,h,V[h]);M=[sp.Matrix(9,9,lambda i,j:W.get(tuple({h:a,b:i,c:j}[v]for v in range(3)),0))for a in range(3)]
    N=[A-z*Z for A,z in zip(M,y)]
    W0=sp.Matrix.hstack(*M,Z).columnspace();W1=sp.Matrix.vstack(*M,Z).rowspace()
    d=[len(W0),len(W1)];print(k,h,'ambient support',d,flush=True)
    I=list(sp.Matrix.hstack(*W0).T.rref()[1]);J0=list(sp.Matrix.vstack(*W1).rref()[1])
    N=[A.extract(I,J0)for A in N]
    A1=sp.Matrix.hstack(*N).T;A2=sp.Matrix.vstack(*N);S1=[]
    for A0 in (A1,A2):
        ops,V0,_,_=reduce(A0,y,8)
        m=sum(z[0]=='pivot'for z in ops);r=V0.rank()+m
        S1.append(dict(pivots=m,generic=r,residual=[[i,j,str(V0[i,j])]for i,j in it.product(range(V0.rows),range(V0.cols))if V0[i,j]]))
    print('stacks',[[(a['pivots'],a['generic'])for a in S1]],flush=True)
    A0=sum((x0*A for x0,A in zip(x,N)),sp.zeros(*d));f=None
    if d[0]==d[1]:f=sp.factor(A0.det())
    print('det',f,flush=True)
    R.append(dict(absent=k,h=h,shape=d,stacks=S1,det=None if f is None else str(f)))
 with Path('FMM-A1401-five-edge-missing-central-pencils-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
