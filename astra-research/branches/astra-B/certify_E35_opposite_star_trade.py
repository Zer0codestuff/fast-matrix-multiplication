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
    a,b=(AG,AH)if flag else (A3,BH)
    local=[a if K==2 else AH,b if K==1 else FULL,CH]
    out=[a if K==0 else AH,b if K==2 else FULL,CH]
    inc=[a if K==1 else AH,FULL,CH]
    return local,out,inc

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
        # Keep small outgoing/incoming basis; add only genuine needed
        # same-edge dyads to span the remaining one-arc residual.
        pool=[(j,x,y)for j in range(3)for x,y in [sides(P,j,k)for k in range(6)]if x and y]
        for q in (1,2,3):
            for J0 in combinations(pool,q):
                C0=[list(V)for V in C]
                for j,x,y in J0:C0[j].append((x,y,None))
                D=final_coeff(C0)
                if D is not None:C=C0;break
            if D is not None:break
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
    return result,rk

def ev(P,T,X,flag=0):
    R=range(len(X[0][0]));S=F(0)
    for i,j in permutations(R,2):
        k=1 if i==0 else 2 if j==0 else 0
        L,O,I=mode(k,flag)
        def loc(a,b,e,f):return sum(u*X[a][(0,1,3)[r] if a==0 and not flag else 2*r if a==2 else r][e][f]for r,u in b.items())
        for a,x,y,g,out,inc,same in T[k]:
            b,c=(a+1)%3,(a+2)%3
            W=sum(loc(c,out,j,z)+loc(c,inc,z,i)for z in R if z not in (i,j))
            W+=(len(R)-2)*loc(c,same,i,j)
            S+=loc(a,x,i,j)*loc(b,y,i,j)*W
    return S

def run(flag=0):
    T=[];C=[]
    for K in range(3):
        V,rk=prepare(K,flag);T.append(V);C.append(dict(type=K,new=sum(g is None for a,x,y,g,o,i,s in V),sinks=sum(g is not None for a,x,y,g,o,i,s in V),pairspan=rk));print(C[-1],flush=True)
    rr=Random(18011);tests=[]
    for n in range(4,9):
        for k in range(3):
            P=[[[[F(rr.randrange(-9,10),rr.randrange(1,8))if i!=j else F(0)for j in range(n)]for i in range(n)]for l in range(4 if a==1 else 3 if a==0 else 2)]for a in range(3)]
            W=[[[[0]*n for _ in range(n)]for r in range(4)]for g in range(3)]
            for i,j in permutations(range(n),2):
                V=mode(1 if i==0 else 2 if j==0 else 0,flag)[0]
                for a,c in product(range(3),range(4)):W[a][c][i][j]=sum(v*P[a][h][i][j]for h,v in V[a][c].items())
            x=ev(P,T,W,flag);y=pinned(W);assert x==y,(n,k,x,y)
        tests.append(dict(m=n,checked=3))
    D=dict(coefficients=T,classes=C,dense_rational_checks=tests,scope='zero distinct-arc core at the sharp excess m−1; directed local repeat witnesses and original independent coefficient replay; not an unrestricted rank bound')
    Path('B-E35-OPPOSITE-STAR-TRADE-EXACT'+('-u'if flag else '')+'.json').write_text(json.dumps(D,indent=2,default=str)+'\n');print({k:v for k,v in D.items()if k!='coefficients'},flush=True)
if __name__=='__main__':run(int(__import__('sys').argv[1]) if len(__import__('sys').argv)>1 else 0)
