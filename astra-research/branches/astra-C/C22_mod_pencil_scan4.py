"""Finite-field 4→3 pencil search between distinct common-axis pairs."""
from collections import defaultdict, Counter
from itertools import combinations,product
from pathlib import Path
import sys,json
import numpy as np
from C22_pair_optimize import BASE,wire_read
from lita_exact_block_rank import dense,write
from C22_prime_reduction import norm,chart,add,reps

def reduce(A,B,p):
 M=np.concatenate([A,B],axis=1).astype(np.int64)%p;n=A.shape[1];r=0;free=[]
 for i in range(n):
  K=np.flatnonzero(M[r:,i]);
  if not len(K):free.append(i);continue
  q=r+int(K[0]);M[[r,q]]=M[[q,r]];M[r]=M[r]*pow(int(M[r,i]),-1,p)%p
  for j in range(len(M)):
   if j!=r and M[j,i]:M[j]=(M[j]-M[j,i]*M[r])%p
  r+=1
 return M,free,r

def null(A,p):
 n=A.shape[1];M,J,r=reduce(A,np.zeros((len(A),0)),p);K=[i for i in range(n) if i not in J];out=[]
 for j in J:
  W=np.zeros(n,dtype=np.int64);W[j]=1
  for q,k in enumerate(K):W[k]=-M[q,j]%p
  out.append(W)
 return out

def inv(A,p):
 n=len(A);W,free,r=reduce(A,np.eye(n,dtype=np.int64),p);return W[:,n:] if r==n else None

def decomp(M,p):
 n=len(M);U=[];v=[]
 for r in range(p):
  for x in null(M-r*np.eye(n,dtype=np.int64),p):U.append(x);v.append(r)
 if len(U)!=n:return None
 Q=np.array(U).T;I=inv(Q,p);assert I is not None;return v,Q,I

def core(T,p,maxrank):
 a,b,c=T.shape;assert a==2
 if b==c:
  for h in range(p):
   X=(T[0]+h*T[1])%p;Y=inv(X,p)
   if Y is not None:break
  else:return None,'singular'
  N=Y@T[1]%p;t=decomp(N,p);new=[]
  if t is None and b+1<=maxrank:
   for i,j,z in product(range(b),range(b),range(1,p)):
    M=N.copy();M[i,j]=(M[i,j]-z)%p;t=decomp(M,p)
    if t is not None:
     W=np.zeros(b,dtype=np.int64);W[j]=z;new.append(([-h,1],X[:,i],W));break
  if t is None:return None,'nonsplit'
  l,Q,I=t;B=X@Q%p
  for i,q in enumerate(l):new.append(([1-h*q,q],B[:,i],I[i]))
  return new,'regular'
 if b<c:
  R,s=core(T.transpose(0,2,1),p,maxrank)
  return (None if R is None else [(x,z,y) for x,y,z in R]),s
 X=T.transpose(1,0,2).reshape(b,2*c);Z=np.array(null(X,p)).reshape(-1,2*c);U=[];P=[]
 for a0,a1 in [(1,k) for k in range(p)]+[(0,1)]:
  K=(a0*Z[:,:c]+a1*Z[:,c:])%p
  for v in null(K,p):
   row=np.r_[a0*v,a1*v]%p;RR,free,r=reduce(np.array([*P,row]),np.zeros((len(P)+1,0)),p)
   if r>len(P):P.append(row);U.append(([a0,a1],v))
   if len(P)==b:
    M0,g,r=reduce(np.array(P).T,X.T,p);assert r==b
    return [(u,z,v) for (u,v),z in zip(U,M0[:b,b:])],'rectangular'
 return None,'no_span'

def check(D,O,p):
 X={}
 for sign,T in ((1,D),(-1,O)):
  for w,u,v,z in T:
   for (i,a),(j,b),(k,c) in product(dense(u).items(),dense(v).items(),dense(z).items()):
    g=(i,j,k);h=(X.get(g,0)+sign*w*a*b*c)%p
    if h:X[g]=h
    else:X.pop(g,None)
 assert not X,len(X)

def split(D,a,p):
    b,c=(a+1)%3,(a+2)%3;Z=[(w,T[a],T[b],T[c]) for w,*T in D];bas=[];co=[]
    for i in range(3):
        u,v=chart([dense(r[1+i]) for r in Z],p);bas.append(u);co.append(v)
    sh=list(map(len,bas));
    if sh[0]!=2 or max(sh)>3:return None,'outside'
    T=np.zeros(sh,dtype=np.int64)
    for j,(w,*_) in enumerate(Z):
        for (u,x),(v,y),(k,z) in product(*(a0[j].items() for a0 in co)):T[u,v,k]=(T[u,v,k]+w*x*y*z)%p
    Y,why=core(T,p,3);
    if Y is None:return None,why
    assert len(Y)<=3;R=[]
    for y in Y:
        T=[None,None,None];w=1
        for k,r in zip((a,b,c),y):
            v={}
            for i,z in enumerate(r):
                if z%p:add(v,bas[(k-a)%3][i],int(z),p)
            T[k],s=norm(v,p);w=w*s%p
        if w:R.append((reps(w,p),*T))
    check(D,R,p);return R,why

def projected(D,a,p,seed):
    r=np.random.default_rng(seed);H=r.integers(0,p,size=(max(max(x[a+1][::2]) for x in D)+1,4),dtype=np.int64)
    return np.array([np.array(x[a+1][1::2],dtype=np.int64)@H[list(x[a+1][::2])]%p for x in D],dtype=np.int64)

L=[0,0,0,1,1,2];Q=[1,2,3,2,3,3]

def run(path,p):
    dims,D=wire_read(path);D=[(int(w),*t) for w,*t in D];N=len(D);R=[[projected(D,a,p,11327+13*a+5*j) for a in range(3)] for j in range(3)];dead=set();new=[];ct=Counter();log=[]
    for a in range(3):
        b,c=(a+1)%3,(a+2)%3;U=defaultdict(list)
        for j,r in enumerate(D):U[r[a+1]].append(j)
        pairs=[(i,j) for G in U.values() for i,j in combinations(G,2)];Q0=np.array(pairs,dtype=np.int64)
        if not len(Q0):continue
        tp=[]
        for J in R:
            for g in (b,c):
                A,B=J[g][Q0[:,0]],J[g][Q0[:,1]];X=(A[:,L]*B[:,Q]-A[:,Q]*B[:,L])%p
                tp.append((X,X[:,::-1]*[1,-1,1,1,-1,1]))
        for i,(r,s) in enumerate(pairs):
            if r in dead or s in dead:continue
            hit=np.ones(len(pairs)-1-i,dtype=bool)
            for X,Y in tp:hit&=Y[i+1:]@X[i]%p==0
            for j in np.flatnonzero(hit)+i+1:
                u,v=pairs[j]
                if u in dead or v in dead or D[r][a+1]==D[u][a+1]:continue
                I=(r,s,u,v);ct[f'axis{a}-shortlisted']+=1
                O,t=split([D[z] for z in I],a,p);ct[f'{a}-{t}']+=1
                if not O:continue
                dead.update(I);new.extend(O);log.append((a,I,t));print('SUCCESS',p,a,I,t,flush=True);break
        print('axis',a,len(pairs),dict(ct),flush=True)
    Y=[w for i,w in enumerate(D) if i not in dead]+new
    S='x'.join(map(str,dims));out=BASE/f'{S}_m{len(Y)}_C22_modpencil4_F{p}.txt.gz';
    if not out.exists():write(out,dims,Y)
    data=dict(input=path.name,p=p,start=N,rank=len(Y),scout=dict(ct),steps=log,output=out.name);(BASE/f'C-FMM-33-modpencil4-F{p}-{S}.json').write_text(json.dumps(data,indent=2)+'\n');print({k:v for k,v in data.items() if k!='steps'},flush=True)

if __name__=='__main__':run(Path(sys.argv[1]),int(sys.argv[2]))
