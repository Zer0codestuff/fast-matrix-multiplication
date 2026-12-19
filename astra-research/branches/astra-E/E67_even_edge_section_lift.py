"""First-order exact section-lift obstruction for the even E25 edge packet."""
from pathlib import Path
from itertools import product
from collections import defaultdict
from sympy import Matrix,zeros,eye
import json
from edge_pair_abstract import TR
p=Path(__file__).resolve().parent
def run():
 J=(7,8,9,10);D=[i for i in range(13)if i not in J];d=len(D)
 C=[tuple(tuple(z[i]for i in D)for z in T)for T in TR if not any(z[i]for z in T for i in J)]
 N=[]
 for T in TR:
    a=[k for k,z in enumerate(T)if any(z[i]for i in J)]
    if not a:continue
    j,=a
    N.append((tuple(T[(j+1)%3][i]for i in D),tuple(T[(j+2)%3][i]for i in D)))
 assert len(C)==len(N)==4
 def tensor(T):
    R=defaultdict(int)
    for X in T:
      for j in range(3):
       for A in product(*(tuple((i,c)for i,c in enumerate(Z)if c)for Z in X[j:]+X[:j])):
        q=tuple(i for i,c in A);c=1
        for _,k in A:c*=k
        R[q]+=c
    return {k:x for k,x in R.items()if x}
 report=[]
 for b in product((0,1),repeat=4):
    F0=Matrix([q[t]for q,t in zip(N,b,strict=True)]).transpose().columnspace();F=len(F0);k=d-F
    U=Matrix.hstack(*F0,eye(d)).columnspace();L=Matrix.hstack(*U[F:],*U[:F]);M=L.inv()
    def f(X):return tuple(M*Matrix(X))
    E=[tuple(f(z)for z in T)for T in C];E0=[tuple(z[:k]+(0,)*F for z in T)for T in E];G=[tuple(f(z)for z in T)for T in N]
    R=tensor(E);zero=not tensor(E0)
    cols=[]
    for i,x in product(range(k),range(F)):
       Y=[]
       for T in E0:
          for j,g in enumerate(T):
             if not g[i]:continue
             A=[*T];a=[0]*d;a[k+x]=g[i];A[j]=tuple(a);Y.append(tuple(A))
       cols.append(tensor(Y))
    for j in range(4):
       for i in range(d):
          a=[0]*d;a[i]=1;cols.append(tensor([(tuple(a),*G[j])]))
    Z=sorted({I for T in [R,*cols]for I in T if sum(i>=k for i in I)==1});A=Matrix([[C.get(t,0)for C in cols]for t in Z]);y=Matrix([R.get(t,0)for t in Z]);r=A.rank();g=A.row_join(y).rank()
    report.append(dict(side_bits=b,quotient_dim=k,row_count=len(Z),rank=r,augmented=g,compatible=r==g,quotient_tensor_zero=zero))
    print(b,k,r,g,flush=True)
 (p/'E67-even-edge-exact-section-first-order.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':run()
