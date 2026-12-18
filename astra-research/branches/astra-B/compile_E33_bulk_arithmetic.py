"""Arithmetic ledger and executable direct rebate maps for the E33 bulk."""
from pathlib import Path
from itertools import product,permutations
from fractions import Fraction as F
from random import Random
from math import comb
import argparse,json,sys,gc
from e12_circuit import Tape,weighted_adjoint

HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E'

def rebate(m):
    D=json.loads((E/'E33-bulk-trace-expansion.json').read_text())
    M=D['two_rebate_output_matrices'];same={tuple(z):F(v) for z,v in D['same_edge_representation']['coefficients']}
    lane=D['repeated_pair_templates']
    coords=list((k,u,v) for k in range(4) for u,v in permutations(range(m),2));I={q:i for i,q in enumerate(coords)}
    A=[Tape(len(coords)) for _ in range(3)];O=[[],[],[]]
    X=[{q:t.atom(i) for q,i in I.items()} for t in A]
    rows=[{(k,u):sum(Y[k,u,v] for v in range(m) if u!=v) for k,u in product(range(4),range(m))} for Y in X]
    cols=[{(k,v):sum(Y[k,u,v] for u in range(m) if u!=v) for k,v in product(range(4),range(m))} for Y in X]
    for j in range(3):
        h,t=(j+1)%3,(j+2)%3;v,w,z=X[j],X[h],X[t]
        for x,y in permutations(range(m),2):
            out=[rows[t][k,y]-z[k,y,x] for k in range(4)]
            inc=[cols[t][k,x]-z[k,y,x] for k in range(4)]
            for k,(rr,cc,orient,u) in enumerate(lane):
                lhs=v[u,x,y] if orient=='row' else sum(v[i,x,y] for i in rr)
                rhs=sum(w[i,x,y] for i in cc) if orient=='row' else w[u,x,y]
                G=sum(a*g+c*z0+(m-2)*same.get((j,k,c0),0)*z[c0,x,y]
                      for c0,(a,g,c,z0) in enumerate(zip(M[0][k],out,M[1][k],inc)))
                for p,q in ((j,lhs),(h,rhs),(t,G)):O[p].append(q.x)
    rank=18*m*(m-1)
    assert all(len(o)==rank for o in O)
    return A,O,coords

def verify(m):
    sys.path.insert(0,str(E))
    from E33_bulk_trace_evaluator import pinned
    A,O,C=rebate(m);R=Random(5196)
    for it in range(4):
        values=[[F(R.randrange(-6,7),R.randrange(1,8)) for _ in C] for p in range(3)]
        V=[t.evaluate(y,o) for t,y,o in zip(A,values,O)];q=sum(x*y*z for x,y,z in zip(*V,strict=True))
        X=[[[[F(0)]*m for j in range(m)] for k in range(4)] for p in range(3)]
        for p,row in enumerate(values):
            for (k,i,j),w in zip(C,row):X[p][k][i][j]=w
        def Z(p,i,j):
            u,v=divmod(i,2);w,z=divmod(j,2)
            return (-1 if v else 1)*X[p][2*v+z][u][w]
        fused=sum(Z(0,i,j)*Z(1,j,k)*Z(2,k,i) for i,j,k in product(range(2*m),repeat=3))
        assert q+fused==pinned(X)
    return dict(m=m,trials=4)

def compare(m,n):
    L=json.loads((HERE/f'LITA-SQUARE-ARITHMETIC-n{n}.json').read_text());q=L['products'];U=L['direct']
    assert 4*n==2*m
    # Rank48 direct costs from standard-basis coefficient-exact PLinOpt
    # witness: 55/57 on inputs, reverse of weighted 89 output is 57.
    V=(55,57,57);trace_r=48*q
    schedules=[]
    for p in set(permutations(V)):
        a=[min(16*x+q*y,n*n*y+48*x) for x,y in zip(U,p,strict=True)]
        schedules.append((sum(a),p,a))
    dtr,perm,trace_c=min(schedules)
    T,O,_=rebate(m);qc=sum(sum(t.live(o)[1].values()) for t,o in zip(T,O));dr=[sum(t.live(o)[1].values()) for t,o in zip(T,O)]
    rebate_r=18*m*(m-1);rank=trace_r+rebate_r;r0=16*comb(m,3);area=4*m*(m-1)
    pinned_D=90*comb(m,3)+15*m*(m-1)
    actual=dtr+qc+rank-area;old=pinned_D+r0-area
    exact_small=[verify(i) for i in (3,4,5)]
    out=dict(m=m,trace_size=2*m,trace_rank=trace_r,trace_direct_per_leg=trace_c,rank48_permutation=perm,
             rebate_rank=rebate_r,rebate_direct_per_leg=dr,products=rank,linear_upper=actual,
             pinned_products=r0,pinned_steiner_direct_budget=pinned_D,pinned_steiner_linear_budget=old,
             nominal_linear_saving=old-actual,combined_scalar_count=rank+actual,
             pinned_steiner_scalar_count=r0+old,compiled_rebate_exact_small_checks=exact_small,
             scope='Independent directed Y coordinates, frozen fused rank path, pinned comparison is the same explicit 15-gate template (not optimal arithmetic)')
    (HERE/f'E33-FUSED-BULK-ARITHMETIC-m{m}.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out,flush=True)

if __name__=='__main__':compare(int(sys.argv[1]) if len(sys.argv)>1 else 96,int(sys.argv[2]) if len(sys.argv)>2 else 48)
