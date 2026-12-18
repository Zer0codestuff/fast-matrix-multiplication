"""Compile cumulative edge↔rebate absorption, with the remaining nonlocal trace."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product,permutations
from random import Random
from math import comb
from pathlib import Path
import json,sys,gc
from e12_circuit import Tape
from compile_E33_bulk_arithmetic import E
from evaluate_mod_fmm import live

HERE=Path(__file__).resolve().parent

def edges(m,patch=False,keep_old=False):
    edges=list(permutations(range(m),2));Z=range(m);d=len(edges)
    coords=list((k,u,v) for k in range(7) for u,v in edges if k<6)+[(6,u,-1) for u in Z]+[(7,-1,-1)]
    # 0..3 raw colours; 4=t3 and 5=t0 per directed edge; 6=ui per
    # name, 7=one g_pi value. The latter are already computed by E32.
    n=len(coords);I={q:i for i,q in enumerate(coords)};T=[Tape(n) for _ in range(3)]
    A=[{q:t.atom(i) for q,i in I.items()} for t in T]
    Y=[{}, {}, {}]
    for j in range(3):
        F0=A[j];g=F0[7,-1,-1]
        for x,y in edges:
            a,b,c,d=(F0[k,x,y] for k in range(4));ap,bp,cp,dp=(F0[k,y,x] for k in range(4))
            cd=c+d;bd=b+d;ac=a+c;ab=a+b;pi=b+cp-g
            M=[(-cd,bd,F0[4,x,y]),(cd,pi,bp+dp+ac+F0[6,x,-1]),(ac,F0[5,x,y],ab),(-ac,ap+bp+cd+F0[6,y,-1],pi)]
            for k in range(12):Y[j][x,y,k]=M[k//3][(k+j)%3]
    O0=[[Y[p][u,v,k].x for u,v in edges for k in range(12)] for p in range(3)]
    R=[[],[],[]]
    if patch:
        D=json.loads((E/'E33-bulk-trace-expansion.json').read_text())
        M=D['two_rebate_output_matrices'];same={tuple(z):F(v) for z,v in D['same_edge_representation']['coefficients']}
        lane=D['repeated_pair_templates']
        rows=[{(k,u):sum(Y[k,u,v] for v in Z if u!=v) for k,u in product(range(4),Z)} for Y in A]
        cols=[{(k,v):sum(Y[k,u,v] for u in Z if u!=v) for k,v in product(range(4),Z)} for Y in A]
        for j in range(3):
            h,t=(j+1)%3,(j+2)%3;v,w,z=A[j],A[h],A[t]
            for x,y in edges:
                out=[rows[t][k,y]-z[k,y,x] for k in range(4)]
                inc=[cols[t][k,x]-z[k,y,x] for k in range(4)]
                Gs=[sum(a*g+c*z0+(m-2)*same.get((j,k,c0),0)*z[c0,x,y] for c0,(a,g,c,z0) in enumerate(zip(M[0][k],out,M[1][k],inc))) for k in range(6)]
                i1=(8,7,6)[j];i4=(0,2,1)[j]
                Y[t][x,y,i1]+=Gs[1];Y[t][x,y,i4]-=Gs[4]
                Gs[0]-=Gs[1];Gs[3]-=Gs[4]
                for k in (0,2,3,5):
                    rr,cc,orient,u=lane[k]
                    lhs=v[u,x,y] if orient=='row' else sum(v[i,x,y] for i in rr)
                    rhs=sum(w[i,x,y] for i in cc) if orient=='row' else w[u,x,y]
                    for p,q in ((j,lhs),(h,rhs),(t,Gs[k])):R[p].append(q.x)
    O=[[Y[p][u,v,k].x for u,v in edges for k in range(12)]+R[p] for p in range(3)]
    if keep_old:return T,O,coords,O0
    return T,O,coords

def verify(m):
    sys.path.insert(0,str(E))
    from E33_bulk_trace_evaluator import pinned
    A,O,C=edges(m);B,Q,C1=edges(m,True);assert C==C1
    Z=Random(5197)
    for it in range(4):
        vals=[[F(Z.randrange(-3,4),Z.randrange(1,5)) for _ in C] for p in range(3)]
        old=zip(*(t.evaluate(v,o) for t,v,o in zip(A,vals,O,strict=True)))
        new=zip(*(t.evaluate(v,o) for t,v,o in zip(B,vals,Q,strict=True)))
        r0=sum(u*v*w for u,v,w in old);r1=sum(u*v*w for u,v,w in new)
        X=[[[[F(0)]*m for j in range(m)] for c in range(4)] for p in range(3)]
        for p,row in enumerate(vals):
            for (k,i,j),w in zip(C,row):
                if k<4:X[p][k][i][j]=w
        def U(p,i,j):
            u,v=divmod(i,2);w,z=divmod(j,2)
            return (-1 if v else 1)*X[p][2*v+z][u][w]
        fused=sum(U(0,i,j)*U(1,j,k)*U(2,k,i) for i,j,k in product(range(2*m),repeat=3))
        assert r0+pinned(X)==r1+fused
    return dict(m=m,trilinear_trials=4)

def compare(m):
    n=m//2;f=HERE/f'E33-MASKED28-BULK-ARITHMETIC-m{m}-full.json'
    if f.exists():
        a=json.loads(f.read_text());trace_products=a['trace_products'];trace_direct=a['trace_direct_per_leg']
    else:
        a=json.loads((HERE/f'LITA-SQUARE-ARITHMETIC-n{n}-full.json').read_text())
        r=a['products'];q=2*n-2;trace_products=48*r-60*q
        trace_direct=[16*d+(r-3*q)*b+40*q for d,b in zip(a['direct'],(55,57,57),strict=True)]
    A,O,C=edges(m);oldD=[sum(live(t,o)[1].values()) for t,o in zip(A,O)]
    del A,O;gc.collect()
    B,Q,C1,O=edges(m,True,True);assert C==C1
    D=[sum(live(t,o)[1].values()) for t,o in zip(B,Q)]
    Dunion=[sum(live(t,x+y)[1].values()) for t,x,y in zip(B,Q,O)]
    Dpatch=[a-b for a,b in zip(Dunion,oldD)]
    r0=12*m*(m-1)+16*comb(m,3);r1=len(Q[0])+trace_products
    old_ell=sum(oldD)+90*comb(m,3)+15*m*(m-1)+r0-len(C)
    ell=sum(D)+sum(trace_direct)+r1-len(C)
    native=(8*(m+6)**3+36*(m+6)**2+34*(m+6)+12)//3-60*(m+6)-7
    d=m+6
    upper_native=7*native-d**3+42*d*d+1050*d-134
    hybrid_delta=-90*comb(m,3)+sum(trace_direct)+sum(Dpatch)+(r1-r0)
    P=dict(m=m,trace_side=2*m,trace_products=trace_products,composed_edge_and_rebate_products=len(Q[0]),trace_direct=trace_direct,
           old_component_rank=r0,old_component_direct_edges=oldD,old_component_linear=old_ell,new_component_rank=r1,new_component_linear=ell,
           new_component_direct_edges_and_rebate=D,whole_matrix_native_rank=native,whole_matrix_hybrid_rank=native-r0+r1,
           appended_direct_per_leg_preserving_entire_native_edge_graph=Dpatch,
           whole_native_linear_upper=upper_native,whole_matrix_hybrid_linear_upper=upper_native+hybrid_delta,
           whole_matrix_linear_upper_difference=hybrid_delta,whole_circuit_scope='Keep every native nontriangle gate/cache, omit the 90 per unordered all-ordinary triangle, append direct trace plus rebate after native raw and edge precomputation, change transpose rank by rank difference. Deferred factors involve only the distinguished synthetic vertex, not ordinary terms.', 
           direct_factor_coordinates=len(C),read_only_exact_checks=[verify(i) for i in (3,4,5)],
           scope='Comparison for the pure bulk plus existing edge component, before embedding its raw inputs into whole E32')
    (HERE/f'E33-E32-HYBRID-ARITHMETIC-m{m}.json').write_text(json.dumps(P,indent=2)+'\n')
    print(P,flush=True)
if __name__=='__main__':compare(int(sys.argv[1]) if len(sys.argv)>1 else 96)
