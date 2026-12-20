"""Find small exact repeat dyads for the sharp opposite-chart column-star trade."""
from pathlib import Path
from itertools import product,permutations,combinations
from random import Random
from fractions import Fraction as F
from collections import defaultdict
import json,time
from sympy import Matrix
from certify_E35_Cstar_nonlocal_bulk import Q
from E33_bulk_trace_evaluator import pinned
from certify_E35_Cstar_opposite_half_zero_core import add

FULL=[{i:1}for i in range(4)]
AH=[{0:1},{1:1},{0:-1},{1:-1}]
A3=[{0:1},{1:1},{0:-1},{2:1}]
BH=[{0:1},{1:1},{},{}]
AG=[{0:1},{1:1},{2:1},{0:-1,1:-1,2:-1}]
CH=[{0:1},{0:-1},{1:1},{1:-1}]

def dims(u):return 1+max(i for v in u for i in v)
def mode(K,flag=0):
    # VW, WV, WW repeated edge classes. For an admissible
    # closing third vertex only two distinct original sets
    # occur. Every leg has the same color condition for e.
    TRI=[{0:1},{1:1},{2:1},{0:-1,1:-1,2:-1}]
    if K in (4,5):
        T=[TRI if k<(2 if K==4 else 1)else FULL for k in range(3)]
        return T,T,T
    L,O,I=((AH,FULL,CH),(CH,AH,FULL),(FULL,CH,AH),(TRI,TRI,TRI))[K]
    return [L]*3,[O]*3,[I]*3

def pair(x,y):
    return {(i,j):a*b for i,a in x.items()for j,b in y.items()if a*b}
def lin(U,C):return add(*[(s,U[k])for k,s in enumerate(C)if s])
def pick(m,v):return add(*[(1,m[k])for k in v])
def sides(P,j,k):
    b=(j+1)%3;a0,b0,phase,i=Q['repeated_pair_templates'][k]
    return pick(P[j],(i,)if phase=='row'else a0),pick(P[b],b0 if phase=='row'else (i,))
def lift(L,d):return Matrix([L[0].get(i,0)*L[1].get(j,0)*L[2].get(k,0)for i,j,k in product(*map(range,d))])
def norm(x,m):
    r=next((x.get(i,0) for i in range(m)if x.get(i,0)),0)
    return ({i:F(v,r)for i,v in x.items()},r)if r else ({},0)
def vectors(n):
    for W in product((-1,0,1),repeat=n):
        if any(W)and next(q for q in W if q)>0:yield {i:v for i,v in enumerate(W)if v}

def prepare(K,flag=0):
    P,O,I=mode(K,flag);v0=list(map(dims,P));raw=[];wants=[];C=[];target=Matrix.zeros(v0[0]*v0[1]*v0[2],1)
    for (j,k,c),z in Q['same_edge_representation']['coefficients']:
        b,t=(j+1)%3,(j+2)%3;X=[None]*3;X[j],X[b]=sides(P,j,k);X[t]=P[t][c];target+=int(z)*lift(X,v0)
    for j in range(3):
        b,t=(j+1)%3,(j+2)%3;w=v0[j]*v0[b]
        u=lambda x,y:Matrix([x.get(i,0)*y.get(k,0)for i,k in product(range(v0[j]),range(v0[b]))])
        L=[sides(P,j,k)for k in range(6)]
        M=[]
        for r,G in enumerate((O,I)):
            H=[Matrix.zeros(w,1)for q in range(dims(G[t]))];T=Q['two_rebate_output_matrices'][r]
            for k,(x,y)in enumerate(L):
                for i,z in lin(G[t],T[k]).items():H[i]+=z*u(x,y)
            M.append(tuple(H))
        W=[Matrix.zeros(w,0),[]]
        def insert(x,y,tag):
            v=u(x,y)
            if W[0].row_join(v).rank()>W[0].cols:W[0]=W[0].row_join(v);W[1].append((x,y,tag));return True
            return False
        for a,b0,g in (((0,1),(0,2),6+(8-j)%3),((2,3),(1,3),(0-j)%3)):
            # Use positive S in the coefficient solve; receiver ratios
            # later account for its original negative sign.
            x,y=pick(P[j],a),pick(P[b],b0)
            insert(x,y,g)
        ZZ=W[0].row_join(Matrix.hstack(*M[0],*M[1]));rank=ZZ.rank()
        for x,y in product(vectors(v0[j]),vectors(v0[b])):
            if W[0].cols==rank:break
            if ZZ.row_join(u(x,y)).rank()==rank:insert(x,y,None)
        for x,y in L:
            if W[0].row_join(Matrix.hstack(*M[0],*M[1])).rank()==W[0].cols:break
            insert(x,y,None)
        wants.append((W,M,u,rank));C.append([(x,y,tag)for x,y,tag in W[1]])
    def final_coeff(allow):
        A=[];keys=[]
        for j,L in enumerate(allow):
            for k,(x,y,_) in enumerate(L):
                b,t=(j+1)%3,(j+2)%3
                for c in range(v0[t]):
                    R=[None]*3;R[j],R[b],R[t]=x,y,{c:1};A.append(lift(R,v0));keys.append((j,k,c))
        M=Matrix.hstack(*A)
        try:a,W=M.gauss_jordan_solve(target)
        except ValueError:return None
        a=a.subs(dict.fromkeys(W,0));assert M*a==target
        return {(j,k,c):F(v)for (j,k,c),v in zip(keys,a,strict=True)if v}
    D=final_coeff(C)
    if D is None:
        # Keep the independent outgoing/incoming basis. Complete its
        # same-edge span with the raw exact dyad palette and prune
        # unnecessary additions, never treating a heuristic miss as a proof.
        C0=[list(V)for V in C];before=[len(z)for z in C0]
        for j in range(3):
            for k in range(6):
                x,y=sides(P,j,k)
                key=lambda u,v:(tuple(sorted(norm(u,v0[j])[0].items())),tuple(sorted(norm(v,v0[(j+1)%3])[0].items())))
                if x and y and key(x,y) not in {key(u,v)for u,v,g in C0[j]}:C0[j].append((x,y,None))
        D=final_coeff(C0);assert D is not None
        for j in range(3):
            for k in range(len(C0[j])-1,before[j]-1,-1):
                X=[list(V)for V in C0];del X[j][k]
                D0=final_coeff(X)
                if D0 is not None:C0=X;D=D0
        C=C0
    if D is None:raise AssertionError(('same-edge',K))
    result=[];rk=[]
    for j,L in enumerate(C):
        b,t=(j+1)%3,(j+2)%3
        W,M,u,rank=wants[j]
        if not L:
            assert all(not any(v)for U in M for v in U);rk.append(rank);continue
        def vector(x,y):return Matrix([x.get(i,0)*y.get(k,0)for i,k in product(range(v0[j]),range(v0[b]))])
        Z=Matrix.hstack(*[vector(x,y)for x,y,tag in L]);rk.append(rank)
        T=[]
        for V in M:
            G=[]
            for q,v in enumerate(V):
                s,p=Z.gauss_jordan_solve(v);s=s.subs(dict.fromkeys(p,0));assert Z*s==v,(K,j,v,Z*s,Z,s,p)
                G.append(s)
            T.append(G)
        for k,(x,y,g)in enumerate(L):
            O0={i:F(U[k])for i,U in enumerate(T[0])if U[k]};I0={i:F(U[k])for i,U in enumerate(T[1])if U[k]};S0={i:D[j,k,i]for i in range(v0[t])if (j,k,i)in D}
            if O0 or I0 or S0:result.append((j,x,y,g,O0,I0,S0))
    if K==2:
        # Exact one-product WW same-edge representative in the
        # quotient by the six immutable receiver pair subspaces.
        keep=[(a,x,y,g,o,i)for a,x,y,g,o,i,z in result if g is not None]
        assert len(keep)==6
        W={0:1,3:-1};A=[];K0=[]
        for j,(a,x,y,g,o,i)in enumerate(keep):
            for q in range(4):
                L=[None]*3;L[a],L[(a+1)%3],L[(a+2)%3]=x,y,{q:1};A.append(lift(L,v0));K0.append((j,q))
        S=Matrix.hstack(*A);assert S.rank()==24 and S.row_join(target).rank()==25
        C=target-lift([W,W,W],v0);z,p=S.gauss_jordan_solve(C);assert not p and S*z==C
        coeff={(j,q):F(v)for (j,q),v in zip(K0,z,strict=True)if v}
        result=[(a,x,y,g,o,i,{q:coeff[j,q]for q in range(4)if (j,q) in coeff})for j,(a,x,y,g,o,i)in enumerate(keep)]
        result.append((0,W,W,None,{},{},W))
    return result,rk

def ev(X,V,W,T):
    S=F(0);Z=tuple(sorted(set(V)|set(W)));V=set(V);W=set(W)
    def loc(a,b,e,f,P):
        H=AH if e in V and f in W else CH if e in W and f in V else FULL
        # AH naturally uses Y0,Y1; CH uses Y0,Y2.
        assert H is P
        return sum(u*X[a][2*r if P is CH else r][e][f]for r,u in b.items())
    for i,j in permutations(Z,2):
        if i in V and j in V:continue
        K=0 if i in V else 1 if j in V else 2
        L,O,I=mode(K);M=W if K<2 else V
        N=tuple(z for z in M if z not in (i,j))
        for a,x,y,g,out,inc,same in T[K]:
            b,c=(a+1)%3,(a+2)%3
            W0=sum(loc(c,out,j,k,O[c])+loc(c,inc,k,i,I[c])for k in N)
            W0+=len(N)*loc(c,same,i,j,L[c])
            S+=loc(a,x,i,j,L[a])*loc(b,y,i,j,L[b])*W0
    return S

def sliced(X,V,W):
    from verify_abstract_triangle_packet_ranks import abstract
    n=len(X[0][0]);V=set(V);W=set(W);I=[(i,u,v) for i in range(4)for u,v in permutations(range(n),2)]
    T=abstract(n);Z=[[X[c][u][v]for c,u,v in I]for X in X];Q=F(0)
    for w,L in T:
        N={u for A in L for k,q in A for c,u,v in (I[k],)}
        if len(N&V)!=1 or len(N&W)!=2:continue
        q=w
        for j,W0 in enumerate(L):q*=sum(Z[j][i]*v for i,v in W0)
        Q+=q
    return Q

def run():
    T=[];C=[]
    for K in range(3):
        V,rk=prepare(K);T.append(V);C.append(dict(type=K,new=sum(g is None for a,x,y,g,o,i,s in V),sinks=sum(g is not None for a,x,y,g,o,i,s in V),pairspan=rk));print(C[-1],flush=True)
    rr=Random(44190);tests=[]
    for a,b in ((1,2),(1,4),(2,3),(2,5),(3,3),(3,6)):
        V=tuple(range(a));W=tuple(range(a,a+b));n=a+b
        for k in range(3):
            X=[[[[F(0) for i in range(n)]for j in range(n)]for r in range(4)]for g in range(3)]
            for i,j in permutations(range(n),2):
                U=AH if i in V and j in W else CH if i in W and j in V else FULL
                for a0 in range(3):
                    R=[F(rr.randrange(-7,8),rr.randrange(1,8))for r in range(dims(U))]
                    for v in range(4):X[a0][v][i][j]=sum(R[h]*c for h,c in U[v].items())
            x=ev(X,V,W,T);y=sliced(X,V,W);assert x==y,(a,b,k,x,y)
        tests.append(dict(V=a,W=b,checked=3))
    D=dict(coefficients=T,classes=C,dense_rational_checks=tests,scope='VWW biflag angular sector, V→W image u, W→V kernel u, both in each leg; no inner core; all projected oriented triangles in the sector')
    Path('B-E35-OPPOSITE-BIFLAG-MIXED-VWW-EXACT-v3.json').write_text(json.dumps(D,indent=2,default=str)+'\n');print({k:v for k,v in D.items()if k!='coefficients'},flush=True)
if __name__=='__main__':run()
