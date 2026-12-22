#!/usr/bin/env python3
"""Extract and independently verify the positive F3 census row, not negation."""
import itertools, json, sys
from pathlib import Path
p = int(sys.argv[1])
root = Path(__file__).parent
src = json.loads((root / f"PRIVATE-WIDTH3-EXCESS3-F{p}-ORBIT-EXACT.json").read_text())
k = 4
example = next(e for e in src["examples"] if e["k"] == k)
I = [[int(i == j) for j in range(3)] for i in range(3)]
vecs = list(itertools.product(range(p), repeat=3))
lift = {}
D = {}
for a in vecs:
    for b in vecs:
        R = [[a_i*b_j % p for b_j in b] for a_i in a]
        P = tuple((R[i//3][i%3]-(i%4==0)*R[0][0]) % p for i in range(1,9))
        if P in lift:
            assert lift[P][2] == R
        else:
            lift[P] = a,b,R
        D[sum(t*p**j for j,t in enumerate(P))] = P
X = [tuple(row) for row in I]+[tuple(x) for h,x in enumerate(src["points"]) if (example["mask"] >> h)&1]
A, B, alpha = [], [], []
for trip in example["encoded_dyads"]:
    raw = [[(t >> (4*i))&15 for i in range(9)] for t in trip]
    R0 = [r[0] for r in raw]
    projections = [tuple((r[i]-int(i%4==0)*r[0])%p for i in range(1,9)) for r in raw]
    assert all(lift[P][2] == [r[i:i+3] for i in (0,3,6)] for P,r in zip(projections,raw))
    Aj, Bj, Qj = [], [], []
    for x in X:
        P = tuple(sum(x[h]*projections[h][c] for h in range(3)) % p for c in range(8))
        a,b,R = lift[P]
        Aj.append(a); Bj.append(b)
        Qj.append((R[0][0]-sum(x[h]*R0[h] for h in range(3))) % p)
    A.append(Aj); B.append(Bj); alpha.append(Qj)
Y = alpha + [[x[h] for x in X] for h in range(3)]
def inv(M):
    n=len(M)
    X=[list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(M)]
    for j in range(n):
        k=next(i for i in range(j,n) if X[i][j])
        X[k],X[j]=X[j],X[k]
        v=pow(X[j][j],-1,p)
        X[j]=[v*u%p for u in X[j]]
        for k in range(n):
            if k!=j:
                X[k]=[(u-X[k][j]*v)%p for u,v in zip(X[k],X[j])]
    assert all(X[i][j]==(i==j) for i in range(n) for j in range(n))
    return [x[n:] for x in X]
W = list(zip(*inv(Y)))[:k]
r=len(X)
factors_A=[[A[i][g] for i in range(k)] for g in range(r)]
factors_B=[[B[i][g] for i in range(k)] for g in range(r)]
checks = 0
for i,j,h,m in itertools.product(range(k),range(k),range(3),range(3)):
    v=sum(W[i][g]*factors_A[g][j][h]*factors_B[g][j][m] for g in range(r))%p
    assert v == (i==j and h==m), (i,j,h,m,v)
    checks+=1
# Full tensor of removed crossings, saved explicitly. A,B factor order is literal.
bank=[]
for i,l,j,h,m in itertools.product(range(k),range(k),range(k),range(3),range(3)):
    if l==j: continue
    v=sum(W[i][g]*factors_A[g][l][h]*factors_B[g][j][m] for g in range(r))%p
    if v!=0: bank.append((i,l,h,j,m,v))
out=dict(p=p,k=k,w=3,private_products=r,features=X,left_factors=factors_A,right_factors=factors_B,output_decoder=W,checked_diagonal_coefficients=checks,nonzero_cross_coefficients=bank)
(root/f"PRIVATE-WIDTH3-EXCESS3-F{p}-ORBIT-WITNESS.json").write_text(json.dumps(out,indent=2)+"\n")
print("PASS",r,checks,len(bank))
