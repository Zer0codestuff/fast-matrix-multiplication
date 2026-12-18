"""Necessary rank-(n+1) tests through a one-dimensional commuting extension."""
from collections import Counter,defaultdict,deque
from itertools import combinations
from pathlib import Path
from random import Random
import gzip,json,sys
import numpy as np
from merge_weighted_pairs_exact import load,read
from obstruction_collision_packet_ranks import basis,inv
from koszul_collision_packet_bounds import local_tensor
HERE=Path(__file__).resolve().parent
P=10000019


def null(A):
    n,m=A.shape;k=0;C=A.copy()%P;J=[]
    for i in range(m):
        u=np.flatnonzero(C[k:,i]);
        if not len(u):continue
        h=k+int(u[0]);C[[h,k]]=C[[k,h]];C[k]=C[k]*pow(int(C[k,i]),-1,P)%P
        v=C[:,i].copy();v[k]=0;C=(C-v[:,None]*C[k])%P;J.append(i);k+=1
        if k==n:break
    R=[]
    for j in sorted(set(range(m))-set(J)):
        X=np.zeros(m,dtype='int64');X[j]=1
        for k,t in enumerate(J):X[t]=-C[k,j]%P
        R.append(X)
    return np.array(R,dtype='int64').reshape(-1,m).T


def im(A):return A[:,basis(A.T)]


def intersect(A,B):
    N=null(np.column_stack((A,-B)));return im(A@N[:A.shape[1]]%P)


def fit(A,B,C):
    x,y,z=map(np.ravel,(A,B,C));Q=np.column_stack((x,y));T=basis(Q)
    if len(T)!=2:return None
    t=inv(Q[T])@z[T]%P
    if np.any((Q@t-z)%P):return None
    return tuple(map(int,t))


def test(T,axis):
    n=T.shape[0];A=T.transpose(axis,(axis+1)%3,(axis+2)%3);rng=Random(107+axis);Z=None
    for _ in range(10):
        W=np.array([[rng.randrange(10) for q in range(n)] for i in range(n)],dtype='int64')
        if len(basis(W))!=n:continue
        M=(W@A.reshape(n,-1)%P).reshape(n,n,n);N=inv(M[0]);
        if N is not None:Z=M[1:]@N%P;break
    if Z is None:return dict(status='no nonsingular sample')
    C={};k=n-1;U=[[] for _ in range(k)];V=[[] for _ in range(k)]
    for i,j in combinations(range(k),2):
        A=(Z[i]@Z[j]-Z[j]@Z[i])%P;r=im(A);t=im(A.T)
        if r.shape[1]>2:return dict(status='obstruction',why='commutator rank >2',rows=r.shape[1])
        if r.shape[1]==2:
            C[i,j]=A;U[i].append(r);U[j].append(r);V[i].append(t);V[j].append(t)
    def line(B):
        if not B:return None
        X=B[0]
        for A in B[1:]:X=intersect(X,A)
        return X
    X,Y=[line(B) for B in U],[line(B) for B in V]
    for j,D in enumerate(X+Y):
        if D is not None and not D.shape[1]:return dict(status='obstruction',why='rank-two commutator planes have no common line',index=j)
    if any(v is None or v.shape[1]!=1 for v in X+Y):return dict(status='insufficient rank-two planes')
    u=[a[:,0] for a in X];v=[a[:,0] for a in Y];G=defaultdict(list)
    for (i,j),A in C.items():
        b=fit(np.outer(u[j],v[i])%P,-np.outer(u[i],v[j])%P,A)
        if b is None or not all(b):return dict(status='obstruction',why='rank-one products from plane intersections do not span commutator',pair=(i,j))
        x,y=b
        for a,b,w in ((j,k+i,x),(i,k+j,y)):G[a].append((b,w));G[b].append((a,w))
    H={0:1};D=deque([0]);
    while D:
        a=D.popleft();x=H[a]
        for b,w in G[a]:
            v0=w*pow(x,-1,P)%P
            if b in H:
                if H[b]!=v0:return dict(status='obstruction',why='inconsistent scaling cycle',edge=(a,b))
            else:H[b]=v0;D.append(b)
    if len(H)!=2*k:return dict(status='disconnected scaling graph')
    u=[h*H[i]%P for i,h in enumerate(u)];v=[h*H[k+i]%P for i,h in enumerate(v)]
    R=[]
    for i,j in combinations(range(k),2):
        if int(v[i]@u[j]-v[j]@u[i])%P:return dict(status='obstruction',why='bottom-right commutator is nonzero',pair=(i,j))
        B=np.zeros((n,k),dtype='int64');B[:,i]=-u[j];B[:,j]=u[i]
        R.extend(np.column_stack((B, Z[j]@u[i]-Z[i]@u[j])))
        B=np.zeros((n,k),dtype='int64');B[:,i]=v[j];B[:,j]=-v[i]
        R.extend(np.column_stack((B, v[j]@Z[i]-v[i]@Z[j])))
    rank=len(basis(np.array(R)%P))
    if rank>k:return dict(status='obstruction',why='inconsistent scalar-corner equations',rank=rank)
    return dict(status='extension not obstructed',rank=rank)


def run(p):
    X=json.load(open(HERE/(Path(p).name.removesuffix('.txt.gz')+'-koszul-packet-rank-obstructions.json')))
    B=[q for q in X if len(q['ids'])==7 and q['span_dims']==[5,5,5] and q['koszul_lower']==6]
    ids={i for b in B for i in b['ids']};F={}
    with gzip.open(p,'rt') as s:
        load(s)
        for i,L in enumerate(s):
            if i in ids:F[i]=read(L)
    out=[]
    for q in B:
        A=local_tensor([F[i] for i in q['ids']]);Z=[]
        for axis in range(3):
            z=test(A,axis);Z.append(z)
            if z['status']=='obstruction':break
        out.append(dict(ids=q['ids'],tests=Z))
    print(dict(Counter(x['tests'][-1].get('why',x['tests'][-1]['status']) for x in out)),flush=True)
    (HERE/(Path(p).name.removesuffix('.txt.gz')+'-commuting-extension-scout.json')).write_text(json.dumps(out,indent=2))

if __name__=='__main__':run(sys.argv[1])
