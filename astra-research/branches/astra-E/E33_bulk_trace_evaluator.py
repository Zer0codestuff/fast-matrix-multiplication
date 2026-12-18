"""Executable pure-bulk trilinear factorization; injectable exact matrix multiply leaf."""
from fractions import Fraction as F
from itertools import product,permutations
from pathlib import Path
from random import Random
import json
from verify_abstract_triangle_packet_ranks import abstract
from certify_E33_Strassen_pair_support_barrier import A as SA,B as SB,C as SC
HERE=Path(__file__).resolve().parent


def evaluate(forms,matmul=None):
    n=len(forms[0][0]);V=range(n);pure=[[[[F(w) if i!=j else F(0) for j,w in enumerate(r)] for i,r in enumerate(M)] for M in X] for X in forms]
    if n<3:return F(0)
    if matmul is None:matmul=lambda A,B:[[sum(A[i][k]*B[k][j] for k in V) for j in V] for i in V]
    def inputs(j,U):
        return [[sum(c*(-1 if k//2 else 1)*pure[j][k][a][b] for k,c in enumerate(U) if c) for b in V] for a in V]
    total=F(0)
    for N,(U,V0,W) in enumerate(zip(SA,SB,SC)):
        X=matmul(inputs(0,U),inputs(1,V0));Y=inputs(2,W)
        total+=sum(X[i][j]*Y[j][i] for i,j in product(V,repeat=2))
    Q=json.load(open(HERE/'E33-bulk-trace-expansion.json'));same=Q['same_edge_representation']['coefficients'];R=Q['two_rebate_output_matrices'];same0={}
    for (r,k,c),s in same:same0[r,k,c]=F(s)
    row=[[[sum(r) for r in X] for X in P] for P in pure]
    col=[[[sum(X[i][j] for i in V) for j in V] for X in P] for P in pure]
    for j in range(3):
        h,t=(j+1)%3,(j+2)%3
        for x,y in permutations(V,2):
            v=pure[j];w=pure[h];z=pure[t];outgoing=[row[t][k][y]-z[k][y][x] for k in range(4)];incoming=[col[t][k][x]-z[k][y][x] for k in range(4)]
            for k,(rows,cols,orient,u) in enumerate(Q['repeated_pair_templates']):
                lhs=v[u][x][y] if orient=='row' else sum(v[i][x][y] for i in rows)
                rhs=sum(w[i][x][y] for i in cols) if orient=='row' else w[u][x][y]
                G=sum(a*b+c*d+(n-2)*same0.get((j,k,c0),0)*z[c0][x][y] for c0,(a,b,c,d) in enumerate(zip(R[0][k],outgoing,R[1][k],incoming)))
                total+=lhs*rhs*G
    return total


def pinned(forms):
    n=len(forms[0][0]);I=[(i,u,v) for i in range(4) for u,v in permutations(range(n),2)];T=abstract(n);Z=[[X[c][u][v] for c,u,v in I] for X in forms]
    ans=F(0)
    for w,L in T:
        y=w
        for j,W in enumerate(L):y*=sum(Z[j][i]*q for i,q in W)
        ans+=y
    return ans


def demo():
    r=Random(31129);R=[]
    for n in range(3,10):
        for k in range(4):
            A=[[[[F(r.randint(-6,6),r.randint(1,7)) for j in range(n)] for i in range(n)] for c in range(4)] for p in range(3)]
            x=evaluate(A);y=pinned(A);assert x==y,(n,k,x,y)
        R.append(dict(n=n,exact_dense_trials=4));print(R[-1],flush=True)
    (HERE/'E33-bulk-trace-evaluator-tests.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':demo()
