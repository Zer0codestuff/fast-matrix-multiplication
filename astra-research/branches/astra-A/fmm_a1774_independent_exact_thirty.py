"""Independent exact wedge and direct-sum witness in physical coordinates."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,json,collections as co
import sympy as sp
from flint import fmpq_mat
P=((0,3),(1,4),(2,5))
def dense(U):
 V=[0]*36
 for j,a in U:V[j]=sp.Rational(a)
 return sp.Matrix(V)
def qrank(A):
 return fmpq_mat([[str(v)for v in R]for R in A]).rref()[1]
def main():
 B=json.loads(Path('FMM-A1538-inner-sequential-v2-3-r153.json').read_text())['formula']
 H=json.loads(Path('FMM-A1724-six-parameter-shared-contact-family-result.json').read_text())['hits']
 S=[[dense(V)for V in W]for W in B]
 slot=[[i for j in I for i in H[j]]for I in P];target=set(sum(slot,[]));assert len(target)==30
 groups=[]
 for I in slot:
    A=[sp.Matrix.hstack(*(S[i][h]for i in I))for h in range(3)]
    frames=[sp.Matrix.hstack(*X.columnspace())for X in A];d=tuple(X.cols for X in frames)
    assert sorted(d)==[4,6,8]
    a=d.index(4);b,c=(a+1)%3,(a+2)%3
    R=list(it.combinations(range(d[a]),2));W=[[Q(0)]*(d[a]*d[b])for _ in range(len(R)*d[c])]
    X=[F.gauss_jordan_solve(A[h])[0]for h,F in enumerate(frames)]
    for q in range(len(I)):
       for j,k in it.product(range(d[a]),repeat=2):
          if j==k:continue
          s=R.index(tuple(sorted((j,k))));e=Q(X[a][j,q])*(-1 if j>k else 1)
          if not e:continue
          for u,v in it.product(range(d[b]),range(d[c])):
             W[s*d[c]+v][k*d[b]+u]+=e*Q(X[b][u,q])*Q(X[c][v,q])
    r=qrank(W)
    assert r==28 and r>9*(d[a]-1)
    groups.append(dict(I=I,shape=d,axis=a,matrix=[len(W),len(W[0])],exact_rank=r,frames=frames))
 W=[sp.Matrix.hstack(*(G['frames'][h]for G in groups))for h in range(3)]
 ranks=[U.rank()for U in W];assert ranks==[18]*3 and all(U.cols==18 for U in W)
 posts=co.Counter();detail=[]
 for i in range(len(S)):
    if i in target:continue
    D=[h for h in range(3)if W[h].row_join(S[i][h]).rank()>18]
    posts[tuple(D)]+=1;detail.append([i,D])
 for G in groups:del G['frames']
 print('three rank10 direct summands; shape',ranks,groups,flush=True)
 print('outside marginal axes (full 30 active)',posts,flush=True)
 with Path('FMM-A1774-independent-exact-thirty-result.json').open('x')as file:json.dump(dict(summands=groups,total=ranks,external=detail),file,indent=2)
if __name__=='__main__':main()
