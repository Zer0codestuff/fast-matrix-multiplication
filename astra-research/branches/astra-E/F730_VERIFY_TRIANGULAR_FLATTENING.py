#!/usr/bin/env python3
"""Independent, stdlib-only exact signed-integer certificate for F730."""
from itertools import product

LA = [[0,1],[0,0],[-1,0],[0,0],[0,0]]
LB = [[0,0],[1,0],[0,1],[0,0],[0,0]]
LD = [[0,0],[0,0],[0,0],[1,0],[0,1]]
RA = [[0,0,0,0,-1],[0,0,0,0,0],[0,0,0,1,0]]
RB = [[0,0,0,0,0],[0,0,0,-1,0],[0,0,0,0,-1]]
RD = [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0]]
L=[LA,LB,LD]; R=[RA,RB,RD]
# Each entry of all six degree-two monomial coefficients.
for i in range(3):
    for j in range(i,3):
        for k,l in product(range(3),range(2)):
            q=sum(R[i][k][v]*L[j][v][l] for v in range(5))
            if i!=j:q+=sum(R[j][k][v]*L[i][v][l] for v in range(5))
            assert q==0,(i,j,k,l,q)

def zeros(n,m):return [[0]*m for _ in range(n)]
def block(grid):
    return [sum(rs,[]) for row in grid for rs in zip(*row)]
def off(l,r):return block([[zeros(5,5),l],[r,zeros(3,2)]])
A,B,D=map(lambda x:off(*x),zip(L,R))
C=block([[[[int(i==j) for j in range(5)] for i in range(5)],zeros(5,2)],[zeros(3,5),zeros(3,2)]])
Z=zeros(8,7)
K=block([[A,B,D],[C,D,Z],[Z,Z,C]])
K0=block([[A,B],[C,D]])
assert (len(K),len(K[0]))==(24,21)
assert (len(K0),len(K0[0]))==(16,14)

def det(x):
    x=[row[:] for row in x];s=p=1
    for i in range(len(x)-1):
        j=next((j for j in range(i,len(x)) if x[j][i]),None)
        if j is None:return 0
        if j!=i:x[i],x[j]=x[j],x[i];s=-s
        v=x[i][i]
        for j in range(i+1,len(x)):
            for k in range(i+1,len(x)):
                z=x[j][k]*v-x[j][i]*x[i][k]
                assert z%p==0
                x[j][k]=z//p
            x[j][i]=0
        p=v
    return s*x[-1][-1]
d=det(K[:21]);d0=det([K0[j] for j in (0,1,2,*range(5,16))])
assert abs(d)==abs(d0)==1
print(f'36 exact quadratic coefficients zero; triangular determinant {d}; unmodified core determinant {d0}.')
