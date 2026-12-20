"""Upper-triangular colour chart: two square products, six rebates per arc."""
from itertools import product,combinations,permutations
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
from random import Random
from sympy import Matrix
from certify_E35_Cstar_nonlocal_bulk import Q
from E33_bulk_trace_evaluator import pinned
from E35_triangle_star_weaker_symbolic_pairs import val,lin,var
import json

C=[{0:1},{1:1},{2:1},{0:-1,1:-1,2:-1}]
def li(*A):return lin(*A)
P=li(C[0],C[2]);D=li(C[0],C[1]);W=[P,D]
K=tuple(product(range(3),repeat=3))
def pair(a,b):return {(i,j):x*y for (i,x),(j,y)in product(a.items(),b.items())}
def lift(j,a,b,c):
    G=[{}, {}, {}];G[j],G[(j+1)%3],G[(j+2)%3]=a,b,c
    return Matrix([G[0].get(i,0)*G[1].get(h,0)*G[2].get(k,0)for i,h,k in K])
def rebase_rows():
    for rr in (0,3):
        v=[]
        for k in (rr,rr+1):
            aa,bb,mode,u=Q['repeated_pair_templates'][k]
            assert mode=='row'
            bb=li(*(C[i]for i in bb))
            v.append((C[u],bb))
        assert v[0][1]==v[1][1]
        q1,q2=(pair(*x)for x in v)
        assert lin(q1,q2)==pair(D,P)
        V=[lin(*[(c,C[i])for i,c in enumerate(Z[k])])for k in (rr,rr+1)for Z in Q['two_rebate_output_matrices']]
        assert V[1]==V[3]
        assert lin(V[0],(-1,V[2]))==(D if rr==0 else lin((-1,D)))
    for k in (2,5):
        aa,bb,mode,u=Q['repeated_pair_templates'][k]
        assert mode=='col'
        assert li(*(C[i]for i in aa))==(D if k==2 else lin((-1,D)))
        assert lin(*[(c,C[i])for i,c in enumerate(Q['two_rebate_output_matrices'][1][k])])==(P if k==2 else lin((-1,P)))
def same():
    want=Matrix.zeros(27,1)
    for (j,k,c),w in Q['same_edge_representation']['coefficients']:
        aa,bb,mode,u=Q['repeated_pair_templates'][k]
        a=li(*(C[i]for i in ((u,)if mode=='row'else aa)));b=li(*(C[i]for i in (bb if mode=='row'else (u,))))
        want+=int(w)*lift(j,a,b,C[c])
    assert want==lift(0,D,D,D)+lift(1,P,P,P)
    return sum(bool(v)for v in want)
def dim_local():
    T=(0,1,2);tags=[('cube',T,b)for b in (0,1)]+[('tri',T[i:]+T[:i],b)for i in range(3)for b in (0,1)]
    U=[tuple(val('sum',t,k)for k in range(3))for t in tags]
    def mat(R,a,b):
        Z=[pair(V[a],V[b])for V in R];keys=sorted(set.union(*(set(V)for V in Z)))
        return Matrix([[V.get(k,0)for V in Z]for k in keys])
    return [mat(U,i,j).rank()for i,j in combinations(range(3),2)]
def evaluate(X):
    n=len(X[0][0]);V=range(n);U=[[[],[]]for p in range(3)]
    def f(X,i,j):return (X[0][i][j]+X[2][i][j],X[0][i][j]+X[1][i][j])
    for p,X0 in enumerate(X):
        for i in V:
            for c in range(2):U[p][c].append([f(X0,i,j)[c]for j in V])
    s=F(0)
    for i,j,k in permutations(V,3):
        s+=U[0][1][i][j]*U[1][1][j][k]*U[2][1][k][i]+U[0][0][i][j]*U[1][0][j][k]*U[2][0][k][i]
    # The displayed 6-count lists the new additions only; the fixed-edge
    # updates remain needed. Evaluate the original-outgoing ranks after
    # rebasing directly, then add all 6 fixed-edge adjustments.
    for p in range(3):
        a,b=(p+1)%3,(p+2)%3
        for i,j in permutations(V,2):
            N=tuple(k for k in V if k!=i and k!=j)
            p0,p1,p2=(U[h][0][i][j]for h in (p,a,b))
            d0,d1,d2=(U[h][1][i][j]for h in (p,a,b))
            s+=p0*p1*sum(U[b][1][j][k]for k in N)+d0*d1*sum(U[b][0][k][i]for k in N)
            # Update both existing same-pair sinks without eliminating
            # their distinct third factors. Combined outgoing update
            # is -B_out-D_out=0 on the two color pair blocks after rebase?
            # k1 fixed term coefficient: -Y1_out -Y2_in;
            # k4: -Y3_out-Y3_in; both same signed fixed dyad D_X P_Y.
            s+=d0*p1*sum(-X[b][1][j][k]-X[b][3][j][k]-X[b][2][k][i]-X[b][3][k][i]for k in N)
            if p==0:s+=len(N)*d0*d1*d2
            if p==1:s+=len(N)*p0*p1*p2
    return s
if __name__=='__main__':
    rebase_rows();nn=same();R=Random(471512);T=[]
    for n in range(3,10):
        for trial in range(3):
            X=[[[[F(R.randrange(-7,8),R.randrange(1,8))if i!=j else F(0) for j in range(n)]for i in range(n)]for c in range(3)]for p in range(3)]
            for Y in X:Y.append([[-sum(Y[k][i][j]for k in range(3))for j in range(n)]for i in range(n)])
            X0=evaluate(X);Y0=pinned(X);assert X0==Y0,(n,trial,X0,Y0)
        T.append({'m':n,'exact_trials':3})
    J=dict(repeat_per_directed_arc=6,fixed_recipient_updates_per_arc=6,nonzero_same_coefficients=nn,same_scope='all 27 exact entries, local residual D_A D_B D_C + P_A P_B P_C',color_core='two diagonal traces',angular_pair_ranks=dim_local(),tests=T)
    Path('B-E35-CSTAR-ALLTHIN-COLOUR-NONLOCAL-EXACT.json').write_text(json.dumps(J,indent=2)+'\n');print(J,flush=True)
