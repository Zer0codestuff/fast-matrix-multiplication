"""Exact constant-pivot certificates for higher-codimension Koszul substitution."""
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
import numpy as np
from sympy import Matrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse,json,random,math
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--seedfile');P.add_argument('--cases',default='*');P.add_argument('--source',required=True);P.add_argument('--max-dim',type=int,default=9)
P.add_argument('--tries',type=int,default=10);P.add_argument('--drop',default='1,2,3,4')
P.add_argument('--dim',default='3,5,7');P.add_argument('--seed',type=int,default=199)
a=P.parse_args()
F,U=seed()
T1=np.concatenate((np.repeat(F[:,None,:],3,axis=1),*[np.roll(U[:3],i,axis=1) for i in range(3)]))
T2=np.concatenate([np.roll(U[3:],i,axis=1) for i in range(3)])
fac=np.concatenate((T1,T2))
if a.seedfile:
    S=[list(map(int,l.split())) for l in Path(a.seedfile).read_text().splitlines()]
    fac=np.asarray([[q[1:],S[S[q[0]][0]][1:],S[q[0]][1:]] for q in S],dtype=np.int64)
C1=tuple(range(len(T1)));C2=tuple(range(len(T1),len(T1)+len(T2)))
cases=[(tuple(r['ids']),r['goal']) for r in json.loads(Path(a.source).read_text())['survivors'] if max(r['result']['dims'])<=a.max_dim]
B0=Matrix(U[1][0].tolist())
for v in Matrix(U[1:3].reshape(6,9).tolist()).T.columnspace():
    if B0.row_join(v).rank()>B0.cols:B0=B0.row_join(v)
B0=B0.row_join(Matrix(U[0].tolist()).T)
assert B0.rank()==8
def bases(ids,m,kind):
    R=Matrix(fac[list(ids),m,:].tolist()).T
    if kind==0:return R[:,list(R.rref()[1])]
    if kind==1:
        I=list(R.T.rref()[1])
        return (R[:,list(R.rref()[1])])*R[I,list(R.rref()[1])].inv()
    if kind in (2,3):
        Q=Matrix.zeros(9,0)
        cand=([v for v in B0.columnspace() if R.row_join(v).rank()==R.rank()]+[v for v in R.columnspace()])
        if kind==3:cand=cand[::-1]
        for v in cand:
            if Q.row_join(v).rank()>Q.cols:Q=Q.row_join(v)
        return Q
def make(ids,mode,kind):
    Q=[bases(ids,(m+mode)%3,kind) for m in range(3)]
    def co(m):
        j=list(Q[m].T.rref()[1]);H=Q[m][j,:].inv()*Matrix.eye(9)[j,:]
        L=H*Matrix(fac[list(ids),(m+mode)%3,:].tolist()).T
        assert Q[m]*L==Matrix(fac[list(ids),(m+mode)%3,:].tolist()).T
        L=L*math.lcm(*[int(v.q) for v in L])
        return np.array(L.T.tolist(),dtype=np.int64)
    A,B,C=(co(i) for i in range(3))
    return np.einsum('ia,ib,ic->abc',A,B,C),[u.tolist() for u in Q]
def charts(A,k,d):
    for K in combinations(range(A),k):
        for V in combinations([i for i in range(A) if i not in K],d):
            yield K,V
def matrix(T,K,V,numerical=False,p=3):
    d=len(V);_,B,C=T.shape
    Z=(0,)*(len(K)*len(V))
    U=list(combinations(range(d),p));J={u:i for i,u in enumerate(combinations(range(d),p+1))}
    if numerical:R=np.zeros((C*len(J),B*len(U)),dtype=np.int64)
    else:R=[{} for _ in range(C*len(J))];cols=[set() for _ in range(B*len(U))]
    for j,w in enumerate(U):
      for l in range(d):
        if l in w:continue
        pos=J[tuple(sorted(w+(l,)))]
        s=(-1)**sum(x<l for x in w)
        if numerical:
            R[C*pos:C*(pos+1),B*j:B*(j+1)]=s*T[V[l]].T
            continue
        E=[tuple(int(t==l*len(K)+q) for t in range(len(Z))) for q in range(len(K))]
        for b,c in product(range(B),range(C)):
          a0=int(T[V[l],b,c])*s
          a1=[-int(T[k,b,c])*s for k in K]
          if a0 or any(a1):
            i=C*pos+c;h=B*j+b;M={}
            if a0:M[Z]=Fraction(a0)
            for e,y in zip(E,a1):
                if y:M[e]=Fraction(y)
            R[i][h]=M;cols[h].add(i)
    return R if numerical else (R,cols,Z)
def mrank(x,p=65521):
    X=x.copy()%p;r=0
    for j in range(X.shape[1]):
      ids=np.flatnonzero(X[r:,j])
      if len(ids)==0:continue
      i=r+ids[0];X[[i,r],j:]=X[[r,i],j:]
      v=X[r,j:]*pow(int(X[r,j]),-1,p)%p
      X[r+1:,j:]=(X[r+1:,j:]-X[r+1:,j,None]*v[None,:])%p
      r+=1
      if r==X.shape[0]:break
    return r
def axpy(A,B,C):
    if not B or not C:return A
    R=A.copy()
    for b,y in B.items():
        for c,z in C.items():
            w=tuple(x+t for x,t in zip(b,c));u=R.get(w,0)-y*z
            if u:R[w]=u
            elif w in R:del R[w]
    return R
def solve(rows,cols,Z,seed,limit,variant=0):
    rr=random.Random(seed);record=[]
    while len(record)<limit:
      B=None
      rvar=[sum(len(x)-(Z in x) for x in D.values()) for D in rows]
      cvar=[sum(len(rows[i][j])-(Z in rows[i][j]) for i in C) for j,C in enumerate(cols)]
      for i,R in enumerate(rows):
        if not R:continue
        for j,q in R.items():
          if not (len(q)==1 and Z in q):continue
          s=(len(R)-1)*(len(cols[j])-1);t=rvar[i]*cvar[j];u=len(R)+len(cols[j])
          h=(s,u,t) if variant==0 else ((t,s,u) if variant==1 else (s+t,u,t))
          k=(*h,rr.random())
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
      if sum(len(q) for R in rows for q in R.values())>300000:break
    return record
def run():
  out={}
  for ix in (range(len(cases)) if a.cases=='*' else map(int,a.cases.split(','))):
    ids,goal=cases[ix];R=[]
    print('case',ix,ids,goal,flush=True)
    for mode in range(3):
      for kind in (2,0,1):
        T,Q=make(ids,mode,kind);N=T.shape[0]
        for k,(d,p) in product(map(int,a.drop.split(',')),[(d,p) for d in map(int,a.dim.split(',')) for p in range(1,d-1) if p!=(d-1)//2 or d%2==0]):
          if k+d>N:continue
          limit=math.comb(d-1,p)*(goal-k)+1
          if limit>min(T.shape[1]*math.comb(d,p),T.shape[2]*math.comb(d,p+1)):continue
          M=[]
          cache={}
          for K,V in charts(N,k,d):
            if V not in cache:cache[V]=mrank(matrix(T,K,V,True,p))
            r=cache[V]
            if r>=limit:
                M.append((r,K,V,np.sum(T[list(K)]!=0)))
          M.sort(key=lambda z:(z[3],-z[0],z[1],z[2]))
          if not M:continue
          print('candidate',ix,mode,kind,k,d,p,limit,len(M),M[:1],flush=True)
          for q,(r,K,V,j) in enumerate(M[:a.tries]):
            pp=solve(*matrix(T,K,V,False,p),a.seed+q,limit,q%3)
            rec=dict(ids=ids,mode=mode,kind=kind,k=k,d=d,p=p,K=K,V=V,generic_cap=r,nonzero=j,limit=limit,pivots=len(pp))
            R.append(rec)
            if len(pp)>=limit:
                rec.update(certificate=pp,bases=Q)
            if len(pp)>=limit or q==0:print(ix,rec|dict(certificate=None,bases=None),flush=True)
            out[ix]=R
            Path(a.out).write_text(json.dumps(out,default=int,separators=(',',':')))
            if len(pp)>=limit:break
          if R[-1]['pivots']>=R[-1]['limit']:break
        if R and R[-1]['pivots']>=R[-1]['limit']:break
      if R and R[-1]['pivots']>=R[-1]['limit']:break
    out[ix]=R
    Path(a.out).write_text(json.dumps(out,default=int,separators=(',',':')))
if __name__=='__main__':run()
