#!/usr/bin/env python3
from pathlib import Path
from itertools import product,combinations
import json
# Reuse only elementary exact quadratic-field arithmetic, not prior fixture data.
src=Path(__file__).parent.parent/'f236-replay'/'check_f236.py'
prefix=src.read_text().split('n=4\nI=ident(n)')[0]
exec(compile(prefix,str(src),'exec'))
def rows(A,r):return [A[i] for i in r]
def cols(A,c):return [[a[j] for j in c] for a in A]
def RP(n):return list(range(n))
def bl(A,n):return (rows(cols(A,RP(n)),RP(n)),rows(cols(A,[n]),RP(n)),rows(cols(A,RP(n)),[n]),rows(cols(A,[n]),[n]))
def sub(A,B):return add(A,scale(-1,B))
def cat(A,B):return [a+b for a,b in zip(A,B)]
def tr(A):return trans(A)
def mm4(a,b):
    # theta^2+theta+1 = 0 over F2.
    return ((a&1)*(b&1)^((a>>1)*(b>>1))) | ((((a&1)*(b>>1))^((a>>1)*(b&1))^((a>>1)*(b>>1)))<<1)
def res(a):
    x,y=a.mod(2);return x | (y<<1)
def pivot(A):
    B=[[res(x) for x in a] for a in A];l=0;P=[]
    for j in range(len(B[0])):
        idx=next((i for i in range(l,len(B)) if B[i][j]),None)
        if idx is None:continue
        B[l],B[idx]=B[idx],B[l];b=mm4(B[l][j],B[l][j]);B[l]=[mm4(x,b) for x in B[l]]
        for i in range(len(B)):
            if i==l or not B[i][j]:continue
            u=B[i][j]
            B[i]=[x^mm4(u,y) for x,y in zip(B[i],B[l])]
        l+=1;P.append(j)
    return P
def rank(A):return len(pivot(A))
def ker1(U):
    c=pivot(U); assert len(c)==len(U)
    j=next(j for j in range(len(U[0])) if j not in c)
    y=mul(inv(cols(U,c)),cols(U,[j]))
    v=[[E(0)] for _ in range(len(U[0]))];v[j]=[E(1)]
    for i,w in zip(c,y):v[i]=[-w[0]]
    return v
def conjugate(A):return [[x.conj() for x in a] for a in A]
def makeZ(L,R,cd,A,n):
    U=mul(mul(inv(A),L),diag(cd));K=ker1(U);W=cat(R,K)
    assert mul(U,W)==cat(ident(n),[[E(0)] for _ in range(n)])
    WI=inv(W)
    Z=[mul(mul(WI,diag([C[i][j]/cd[j] for j in range(n+1)])),W) for i in range(len(C))]
    return Z,WI
def coal(A,ls):
    out=scale(0,A[0])
    for a,l in zip(A,ls):out=add(out,scale(l,a))
    return out
n=6;r=7
C=[[E(x) for x in v] for v in [(1,0,1,0,0,0,1),(0,1,1,0,0,0,0),(0,0,0,1,0,1,0),(0,0,0,0,1,1,0)]]
ones=[[E(1)] for _ in range(n)]
G=cat(ident(n),ones)+[[E(1)]*n+[E(n+1)]]
L=rows(inv(G),RP(n));R=cols(G,RP(n))
B=[mul(mul(L,diag(c)),R) for c in C]
hist={}
for a in product((0,1),repeat=4):
    rk=rank(coal(B,a));hist[rk]=hist.get(rk,0)+1
assert hist.get(n,0)==0
theta=E(0,1);a=[E(1),theta,E(1),theta]
A=coal(B,a);cd=[sum(u*v for u,v in zip(a,b)) for b in tr(C)]
assert rank(A)==n and all(res(x)!=0 for x in cd)
M=[mul(inv(A),b) for b in B]
comm={(i,j):sub(mul(M[i],M[j]),mul(M[j],M[i])) for i,j in combinations(range(4),2)}
for ij in comm:assert rank(comm[ij])==2
for i in range(2,4):
    for x,y in combinations([(0,1),(0,i),(1,i)],2):
        assert rank(cat(comm[x],comm[y]))==3
# Equal decoder lines at slots 0,6 admit a genuinely non-base gauge.
T=ident(r);T[0][6]=2*theta
L2=mul(L,T);R2=mul(inv(T),R)
assert L2!=conjugate(L2) and R2!=conjugate(R2)
assert [mul(mul(L2,diag(c)),R2) for c in C]==B
records=[]
for La,Ra in [(L2,R2),(conjugate(L2),conjugate(R2))]:
    Z,P=makeZ(La,Ra,cd,A,n)
    xi=bl(Z[0],n)[1];h=next(i for i in range(n) if res(xi[i][0]));g=E(1)/xi[h][0]
    GG=diag([E(1)]*n+[g]);GGI=inv(GG)
    records.append(([mul(mul(GGI,z),GG) for z in Z],mul(GGI,P)))
assert records[0][0]==records[1][0]
assert mod(records[0][1],2)==mod(records[1][1],2)
projector_checks=0;group_ranks=[]
for J in [[0,6],[1],[2],[3],[4],[5]]:
    P=records[0][1];Q=records[1][1]
    d=diag([E(j in J) for j in range(r)])
    proj=mul(mul(P,d),inv(P))
    assert proj==mul(mul(Q,d),inv(Q))
    aa=next(i for i,c in enumerate(C) if c[J[0]]!=0)
    S=scale(C[aa][J[0]]/cd[J[0]],mul(A,bl(proj,n)[0]))
    assert S==conjugate(S)
    assert S==mul(mul(cols(L,J),cols(rows(diag(C[aa]),J),J)),rows(R,J))
    assert rank(S)==len(J)
    group_ranks.append(rank(S));projector_checks+=r*r
print(json.dumps(dict(status='PASS',shape=[n,n,len(C)],rank=r,slack=1,base_slice_rank_histogram=hist,base_unit_slices=0,extension_degree=2,unit_extension_slice_rank=rank(A),commutator_minor_pairs=len(comm),joint_group_ranks=group_ranks,projector_coefficients_cross_conjugate=projector_checks,physical_tensor_coefficients=len(C)*n*n,nonbase_exact_tape_has_base_reduction=True),indent=2))
