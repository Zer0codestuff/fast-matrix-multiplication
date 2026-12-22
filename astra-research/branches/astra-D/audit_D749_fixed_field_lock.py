from collections import defaultdict
from itertools import product,combinations
from math import comb
import json

P,N,S,K=10007,8,1,2
L=3*K+1
J=(1,2,3,4)
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def mm(a,b):return [[sum(x*y for x,y in zip(row,col))%P for col in zip(*b)] for row in a]
def trace(a):return sum(a[i][i] for i in range(len(a)))%P
def mat(rows):return [list(row) for row in rows]
def cr(a,b):return [[(x-y)%P for x,y in zip(r,s)] for r,s in zip(mm(a,b),mm(b,a))]
def rank(a):
    rows=[[x%P for x in r] for r in a]
    h,k=0,len(rows[0])
    for j in range(k):
        q=next((i for i in range(h,len(rows)) if rows[i][j]),None)
        if q is None:continue
        rows[h],rows[q]=rows[q],rows[h]
        hrow=rows[h]; ip=pow(hrow[j],-1,P)
        hrow=[(x*ip)%P for x in hrow]; rows[h]=hrow
        for i in range(h+1,len(rows)):
            z=rows[i][j]
            if z: rows[i]=[(x-z*y)%P for x,y in zip(rows[i],hrow)]
        h+=1
        if h==len(rows):break
    return h
def pair_comm_rank(a,b):
    rows=[]
    for i,j in product(range(N),repeat=2):
        u=[[0]*N for _ in range(N)];u[i][j]=1
        rows.append([x for r in cr(u,a)+cr(u,b) for x in r])
    return rank(rows)
def μ(abc):return trace(mm(mm(abc[0],abc[1]),abc[2]))
def scale(c,M):return [[(c*x)%P for x in row] for row in M]
def edges(M):return [(i*N+j,x) for i,r in enumerate(M) for j,x in enumerate(r) if x]
def make(typ,a,row):
    A=eye(N);B=eye(N);C=eye(N)
    if typ==0:
        C[0][0]=a
        for i in range(1,N-1):C[i][i+1]=1
    elif typ==1:
        C[0][0]=a
        C[N-1][1]=1
    else:
        A[0][0]=a
        B[N-1][N-1]=0
        C[N-1][N-1]=C[N-2][N-2]=0
    assert row is None or typ==1
    if row is not None:C[0][N-1]=row
    return A,B,C
def feat(g,t,leg):
    # normalized degree < K in t; one scaling per leg keeps joint feature labels distinct.
    return tuple((leg+1)*(1+(g+t)*x)%P for x in range(1,1+len(J)))
def w(t): return (-1)**(t+1)*comb(L,t)
def atoms(typ,a,row,g):
    out=[]
    for t in range(1,L+1):
        maps=make(typ,a,row)
        for i,M in enumerate(maps):
            for j,c in zip(J,feat(g,t,i)):
                assert M[0][j]==0
                M[0][j]=c
        out.append(tuple(scale(t*(w(t) if i==0 else 1),M) for i,M in enumerate(maps)))
    return out

assert all(w(t)%P and (w(t)*t**3-w(1))%P for t in range(2,L+1))
chosen=[]; used=set()
for typ in range(3):
    offset=N-1 if typ<2 else N-3
    for _ in range(2*S+1):
        i=len(chosen); g=100*(i+1)
        for a in range(1,P):
            if typ==0 and a==1:continue
            tau=(a+offset)%P
            mu=[(w(t)*t**3*tau)%P for t in range(1,L+1)]
            if tau and mu[0] not in used and all(x['distinguished'] not in mu for x in chosen): break
        else: raise AssertionError('trace labels')
        if typ==1:
            for r in range(P):
                trial=atoms(typ,a,r,g)
                Q=mm(mm(*trial[0][:2]),trial[0][2])
                if all(pair_comm_rank(data['product'],Q)==N*N-1 for data in chosen if data['typ']==0):break
            else: raise AssertionError('coupler')
            row=r
        else:row=None
        st=atoms(typ,a,row,g)
        actual_mu=[μ(z) for z in st]
        assert actual_mu==mu
        used.update(mu)
        assert all([rank(M) for M in z]==([N]*3 if typ<2 else [N,N-1,N-2]) for z in st)
        co=defaultdict(int)
        for abc in st:
            for (i,u),(j,v),(k,z) in product(*(edges(M) for M in abc)):
                co[i,j,k]=(co[i,j,k]+u*v*z)%P
        assert not any(co.values())
        chosen.append(dict(typ=typ,distinguished=mu[0],g=g,matrices=st,product=mm(mm(*st[0][:2]),st[0][2])))
for i,T in enumerate(chosen):
    assert sum(μ(X)==T['distinguished'] for Y in chosen for X in Y['matrices'])==1
    for U in chosen[i+1:]:
        if (T['typ'],U['typ'])==(0,1):assert pair_comm_rank(T['product'],U['product'])==N*N-1
factors=[abc for data in chosen for abc in data['matrices']]
for leg in range(3):
    for A,B in combinations(factors,2):
        assert rank([[A[leg][0][j] for j in J],[B[leg][0][j] for j in J]])==2
print(json.dumps({'p':P,'N':N,'s':S,'marker_order':K,
                  'stencils':len(chosen),'null_stencils_exact':True,
                  'trace_and_matrix_rank_fingerprints_exact':True,
                  'commutant_rank_tests':9,'commutant_target_rank':N*N-1,
                  'marker_pair_tests':3*comb(len(factors),2)},indent=2))
