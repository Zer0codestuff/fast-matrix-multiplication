#!/usr/bin/env python3
from itertools import combinations
import json
def gmul(a,b):
    v=0
    while b:
        if b&1:v^=a
        b>>=1;a<<=1
        if a&8:a^=11
    return v
def ginv(x):return next(y for y in range(1,8) if gmul(x,y)==1)
def trace(x):
    y=gmul(x,x);z=gmul(y,y)
    t=x^y^z
    assert t in (0,1)
    return t
def bitvec(x):return [(x>>j)&1 for j in range(3)]
def mm(A,B):return [[sum(x*y for x,y in zip(a,b))%2 for b in zip(*B)] for a in A]
def tr(A):return list(map(list,zip(*A)))
def rank2(A):
    if not A or not A[0]:return 0
    m=len(A[0]);rows=[sum(x<<j for j,x in enumerate(a)) for a in A]
    pivot={}
    for v in rows:
        while v:
            h=v.bit_length()-1
            if h in pivot:v^=pivot[h]
            else:pivot[h]=v;break
    return len(pivot)
def inv2(A):
    n=len(A)
    W=[a+[int(i==j) for j in range(n)] for i,a in enumerate(A)]
    for k in range(n):
        i=next(i for i in range(k,n) if W[i][k])
        W[i],W[k]=W[k],W[i]
        for j in range(n):
            if j!=k and W[j][k]:W[j]=[x^y for x,y in zip(W[j],W[k])]
    return [a[n:] for a in W]
def xor(A,B):return [[x^y for x,y in zip(a,b)] for a,b in zip(A,B)]
def prod_tape():
    out=[]
    for i in range(3):
        vec=[int(i==j) for j in range(3)]
        c=gmul(1<<i,1<<i)
        for j in range(3):
            if j!=i:c^=gmul(1<<i,1<<j)
        out.append((vec,vec,c))
    for i,j in combinations(range(3),2):
        vec=[int(k==i or k==j) for k in range(3)]
        out.append((vec,vec,gmul(1<<i,1<<j)))
    return out
J=[3,5,7]
A={a:[gmul(ginv(a),u) for u in J] for a in range(1,8)}
assert all(trace(gmul(a,u))==1 for a,J_a in A.items() for u in J_a)
assert all(ginv(T[0])^ginv(T[1])^ginv(T[2])==0 for T in A.values())
assert all(sum(u in T for T in A.values())==3 for u in range(1,8))
pair=[[trace(gmul(1<<i,1<<j)) for j in range(3)] for i in range(3)]
pair_i=inv2(pair)
def one(m):
    n=3*m;tape=[]
    for d in range(m):
        for a,b,c in prod_tape():
            b=mm([b],pair_i)[0] # second input coordinates use dual basis
            tape.append(([0]*(3*d)+a+[0]*(3*(m-1-d)),[0]*(3*d)+b+[0]*(3*(m-1-d)),c))
    Ga={a:[j for j,t in enumerate(tape) if t[-1]==a] for a in range(1,8)}
    Z={};D={}
    checks=0
    for u in range(1,8):
        S=[j for j,t in enumerate(tape) if trace(gmul(u,t[-1]))]
        L=tr([tape[j][0] for j in S]);R=[tape[j][1] for j in S]
        M=mm(L,R)
        M0=[[0]*n for _ in range(n)]
        for d in range(m):
            for i in range(3):
                # Slice matrix acts on the right, with left input in the primal coordinates.
                M0[3*d+i][3*d:3*d+3]=bitvec(gmul(u,1<<i))
        assert M0==M
        Q0=mm(mm(R,inv2(M)),L)
        assert mm(Q0,Q0)==Q0
        Delta=xor(Q0,[[int(i==j) for j in range(len(S))] for i in range(len(S))])
        assert rank2(Delta)==len(S)-n
        for a in range(1,8):
            if not trace(gmul(a,u)):continue
            local=[S.index(x) for x in Ga[a]]
            D[u,a]=[[Delta[i][j] for j in local] for i in local]
            assert rank2(D[u,a])<=len(S)-n
            checks+=len(local)**2
        Z[u]=len(S)-n
    for a,T in A.items():
        local=Ga[a];W=[[int(i==j) for j in range(len(local))] for i in range(len(local))]
        assert xor(xor(D[T[0],a],D[T[1],a]),D[T[2],a])==W
    return dict(lanes=m,rank_tape=len(tape),lower=(63*m+10)//11,defect_principal_coefficients=checks,physical_coefficients=7*n*n)
print(json.dumps(dict(status='PASS',base_triangle=J,incidence=3,fixtures=[one(m) for m in (1,2,3,4)]),indent=2))
