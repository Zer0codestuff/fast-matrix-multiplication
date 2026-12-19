"""Find constant Koszul pivots on charts of the quotient-by-a-line T1 substitution."""
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
import numpy as np
from sympy import Matrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse,json,random
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--charts',default='1,2,3,4,5,6,7')
P.add_argument('--limit',type=int,default=181);P.add_argument('--seed',type=int,default=193)
P.add_argument('--retry',type=int,default=1)
a=P.parse_args()
F,U=seed();T1=np.concatenate((np.repeat(F[:,None,:],3,axis=1),*[np.roll(U[:3],i,axis=1) for i in range(3)]))
v=np.array(U[1][0]).tolist()
Q=Matrix(v)
A=Matrix(U[1:3].reshape(6,9).tolist()).T
for u in A.columnspace():
    if Q.row_join(u).rank()>Q.cols:Q=Q.row_join(u)
assert Q.cols==5
Q=Q.row_join(Matrix(U[0].tolist()).T);assert Q.rank()==8
J=Q.T.rref()[1]
L=Q[list(J),:].inv()*Matrix.eye(9)[list(J),:]
T1=np.array([[[int(x) for x in L*Matrix(y.tolist())] for y in u] for u in T1],dtype=np.int64)
T=np.einsum('ia,ib,ic->abc',T1[:,0],T1[:,1],T1[:,2])
Z=(0,)*7
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def axpy(A,B,C):
    if not B or not C:return A
    R=A.copy()
    for b,y in B.items():
        for c,z in C.items():
            w=plus(b,c);u=R.get(w,0)-y*z
            if u:R[w]=u
            elif w in R:del R[w]
    return R
def matrix(k):
    V=[i for i in range(8) if i!=k]
    U=list(combinations(range(7),3));J={u:i for i,u in enumerate(combinations(range(7),4))}
    L=[{} for _ in range(280)];C=[set() for _ in range(280)]
    for j,w in enumerate(U):
      for l in range(7):
        if l in w:continue
        pos=J[tuple(sorted(w+(l,)))]
        s=(-1)**sum(x<l for x in w)
        e=tuple(int(x==l) for x in range(7))
        for b,c in product(range(8),repeat=2):
          a0=int(T[V[l],b,c])*s;a1=int(T[k,b,c])*(-s)
          if a0 or a1:
            i=8*pos+c;h=8*j+b;M={}
            if a0:M[Z]=Fraction(a0)
            if a1:M[e]=Fraction(a1)
            L[i][h]=M;C[h].add(i)
    return L,C
def solve(rows,cols,seed):
    rr=random.Random(seed);record=[]
    while len(record)<a.limit:
      B=None
      for i,R in enumerate(rows):
        if not R:continue
        for j,q in R.items():
          if not (len(q)==1 and Z in q):continue
          k=((len(R)-1)*(len(cols[j])-1),len(R)+len(cols[j]),rr.random())
          if B is None or k<B[0]:B=(k,i,j,q[Z])
      if B is None:break
      _,i,j,d=B
      record.append((int(i),int(j),str(d)))
      A=rows[i].copy();del A[j]
      for k in list(rows[i]):cols[k].remove(i)
      rows[i]={}
      W={k:{e:b/d for e,b in q.items()} for k,q in A.items()}
      for k in list(cols[j]):
        M=rows[k].pop(j)
        for l,B in W.items():
            old=rows[k].get(l,{})
            x=axpy(old,M,B)
            if x:
                rows[k][l]=x
                if not old:cols[l].add(k)
            elif old:
                del rows[k][l];cols[l].remove(k)
      cols[j]=set()
    return record
D={}
for i in map(int,a.charts.split(',')):
    best=[]
    for j in range(a.retry):
        P0=solve(*matrix(i),seed=a.seed+i*100+j)
        if len(P0)>len(best):best=P0
        if len(best)>=a.limit:break
    print(i,len(best),flush=True);D[str(i)]=best
    Path(a.out).write_text(json.dumps(dict(basis=Q.tolist(),pivot_records=D),default=str,separators=(',',':')))
