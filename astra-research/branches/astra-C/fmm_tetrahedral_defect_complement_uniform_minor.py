"""Laurent elimination for a uniform Koszul lower bound on abcd=1."""
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
import numpy as np
import argparse,json,random
from fmm_ballard_c4_involution import base
ZERO=(0,0,0)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def axpy(A,B,C):
    if not B or not C:return A
    R=A.copy()
    for b,y in B.items():
        for c,z in C.items():
            w=add(b,c);u=R.get(w,0)-y*z
            if u:R[w]=u
            elif w in R:del R[w]
    return R
def kosz(T,d):
 m,b,c=T.shape;J=list(combinations(range(m),d));K={z:i for i,z in enumerate(combinations(range(m),d+1))}
 X=np.zeros((len(K)*c,len(J)*b),dtype=np.int64)
 for j,u in enumerate(J):
    for i in range(m):
        if i in u:continue
        k=K[tuple(sorted(u+(i,)))]
        X[k*c:k*c+c,j*b:j*b+b]=(-1)**sum(v<i for v in u)*T[i].T
 return X
def run(rows,cols,seed,policy,stop):
   pr=random.Random(seed);record=[]
   rr=len(rows)
   while len(record)<stop:
     P=[]
     for i,L in enumerate(rows):
        if not L:continue
        for j,M in L.items():
            if len(M)!=1:continue
            u,v=next(iter(M.items()))
            c=(len(L)-1)*(len(cols[j])-1)
            key=(c+policy*sum(abs(x) for x in u),len(L)+len(cols[j]),pr.random())
            if not P or key<P[0]:P=[key,i,j,u,v]
     if not P:break
     _,i,j,u,v=P
     record.append(dict(row=int(i),col=int(j),exp=u,coefficient=str(v)))
     A=rows[i].copy();del A[j]
     for k in list(rows[i]):cols[k].remove(i)
     rows[i]={}
     W={k:{sub(a,u):b/v for a,b in q.items()} for k,q in A.items()}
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
     if len(record)%30==0:
        print('pivot',len(record),'entries',sum(map(len,rows)),flush=True)
   return record
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--seed',type=int,default=145)
P.add_argument('--policy',type=int,default=3);P.add_argument('--projections',type=int,default=2)
P.add_argument('--pivot-limit',type=int,default=242)
a=P.parse_args()
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
U=V[11:15,1,:8]
A=np.einsum('ia,ib,ic->abc',V[11:,0,:8],V[11:,1,:8],V[11:,2,:8])
Ts=[A]+[-np.einsum('i,j,k->ijk',u,u,u) for u in U]
exp=[ZERO,(1,0,0),(0,1,0),(0,0,1),(-1,-1,-1)]
rng=np.random.default_rng(a.seed);port=[]
for runid in range(a.projections):
    L=rng.integers(-2,3,size=(7,8),dtype=np.int64)
    M=np.array([kosz(np.einsum('ia,abc->ibc',L,T),3) for T in Ts])
    rows=[{} for i in range(M.shape[1])];cols=[set() for i in range(M.shape[2])]
    for k,i,j in np.argwhere(M!=0):
        rows[i].setdefault(j,{})[exp[k]]=Fraction(int(M[k,i,j]));cols[j].add(i)
    print('start',runid,'entries',sum(map(len,rows)),flush=True)
    rec=run(rows,cols,a.seed+runid,a.policy,a.pivot_limit)
    print('pivots',len(rec),flush=True)
    port.append(dict(projection=L.tolist(),monomial_pivots=rec,pivots_count=len(rec),remainder=[(int(i),int(j),[(e,str(c)) for e,c in term.items()]) for i,row in enumerate(rows) for j,term in row.items()]))
    Path(a.out).write_text(json.dumps(dict(records=port),separators=(',',':')))
    if len(rec)>=241:break
