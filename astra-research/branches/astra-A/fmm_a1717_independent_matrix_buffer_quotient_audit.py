"""Reproduce the two/three shared-ray quotient ranks and contrast the
saturated matrix-brick lemma against deterministic exact random instances."""
from pathlib import Path
import collections as co,itertools as it,random,json
from flint import fmpq as Q,fmpq_mat as M
def test_tensor():
 # A=x,p,q,a; B=y,z,b; C=c,l,d.
 terms=[
 [[1,0,0,0],[1,0,0],[1,1,0]],
 [[0,1,0,0],[0,-1,1],[1,1,1]],
 [[0,-1,0,1],[-1,-1,1],[1,0,0]],
 [[0,0,1,0],[0,1,0],[0,0,1]]]
 R=[]
 for kill in ((0,1),(0,2),(1,2),(0,1,2)):
    Z=co.defaultdict(int);D=[tuple(j for j in range(n)if h not in kill or j!=l)for h,(n,l)in enumerate(((4,3),(3,2),(3,1)))]
    for T in terms:
       for I in it.product(*D):
          z=T[0][I[0]]*T[1][I[1]]*T[2][I[2]]
          if z:Z[I]+=z
    F=[]
    for h in range(3):
       p,q=(h+1)%3,(h+2)%3
       F.append(M([[Z[tuple(i if k==h else j if k==p else l for k in range(3))]for j,l in it.product(D[p],D[q])]for i in D[h]]).rank())
    assert max(F)==(3 if len(kill)==2 else 2)
    R.append(dict(kill=kill,flatten=F))
 return R
def ri(S):
 R,r=S.rref();return [next(j for j,z in enumerate(row)if z)for row in R.tolist()[:r]]

def tests():
 G=random.Random(1717);R=co.Counter()
 # Assemble mixed-free matrices by modifiable shared rows/columns.
 # Small integer alphabet increases singular and saturated incidence.
 for n,m,N,K in [(2,2,2,2),(3,3,2,2),(4,5,3,2),(4,4,4,5)]:
    for s in range(2000):
       a=n-1;b=m-1
       S=M([[G.randrange(-1,2)for j in range(m)]for i in range(n)])
       E=M([[G.randrange(-1,2)for j in range(K)]for i in range(N)])
       if all(E[i,j]==0 for i in range(1,N)for j in range(1,K)):continue
       F=M(n+N-1,m+K-1)
       for i,j in it.product(range(n),range(m)):F[i,j]=S[i,j]
       for i,j in it.product(range(N),range(K)):F[a+i,b+j]+=E[i,j]
       r=S.rank()
       if F.rank()!=r:continue
       J=ri(S);C=M([[S[i,j]for j in J]for i in range(n)])
       I=ri(C.transpose());A=M([[C[i,j]for j in range(r)]for i in I])
       D=A.solve(M([[S[i,j]for j in range(m)]for i in I]))
       assert C*D==S
       x=A.solve(M([[i==a]for i in I]))
       J1=ri(D);B=M([[D[i,j]for j in J1]for i in range(r)])
       y=B.transpose().solve(M([[j==b]for j in J1])).transpose()
       assert C*x==M([[i==a]for i in range(n)]) and y*D==M([[j==b for j in range(m)]])
       z=(y*x)[0,0];assert z
       S[a,b]-=1/z;assert S.rank()==r-1;R[str(r)]+=1
 assert R and sum(R.values())>0
 return R
U=test_tensor();V=tests();print(U,dict(V),flush=True)
with Path('FMM-A1717-independent-matrix-buffer-quotient-audit-result.json').open('x')as file:json.dump(dict(quotients=U,saturated_examples=V),file,indent=2)
