"""Compile and verify signed-addition DAGs for integer matrix multiplication schemes."""
import argparse, heapq, itertools, json, time
from collections import Counter,defaultdict
from pathlib import Path
import numpy as np


def canon(a,b):
 if abs(a)>abs(b):a,b=b,a
 if a<0:a,b=-a,-b
 return a,b

def contributions(a):
 R={};V=sorted(a)
 for i,v in enumerate(V):
    n=a[v]
    if n>=2:R[canon(v,v)]=n//2
    for w in V[:i]:R[canon(v,w)]=min(n,a[w])
 return R

def tokens(row):
 q=Counter()
 for i,v in enumerate(row,1):
    if v:q[i if v>0 else -i]=abs(int(v))
 return q

def add_token(v,i,n=1):
 if not i:return
 t=v.get(-i,0)
 if t:
    r=min(t,n);v[-i]-=r;n-=r
    if not v[-i]:del v[-i]
 if n:v[i]+=n

def cse(M):
 m,n=M.shape;V=[tokens(row) for row in M];R=[contributions(v) for v in V];H=defaultdict(Counter);N=Counter();heap=[];A=[]
 for i,rs in enumerate(R):
    for t,c in rs.items():H[t][i]=c;N[t]+=c
 for t,c in N.items():
    if c>1:heapq.heappush(heap,(-c,t))
 while heap:
    nn,t=heapq.heappop(heap)
    if N[t]!=-nn or -nn<2:continue
    a,b=t;z=n+len(A)+1;A.append(t);I=list(H[t]);W=set()
    for i in I:
       v=V[i];ls=R[i];count=ls[t]
       for t0,c in ls.items():
          del H[t0][i];N[t0]-=c;W.add(t0)
       s=1 if v.get(a,0) and v.get(b,0) else -1;x,y=a*s,b*s
       v[x]-=count;v[y]-=count
       if not v[x]:del v[x]
       if y!=x and not v[y]:del v[y]
       add_token(v,s*z,count)
       r=contributions(v);R[i]=r
       for t0,c in r.items():H[t0][i]=c;N[t0]+=c;W.add(t0)
    for t0 in W:
       if N[t0]>1:heapq.heappush(heap,(-N[t0],t0))
 D=[]
 for R in V:
    q=[j for j in sorted(R) for k in range(R[j])];r=0
    for w in q:
        if r:A.append((r,w));r=n+len(A)
        else:r=w
    D.append(r)
 return n,A,D

def forest(M):
 m,n=M.shape;L=np.sum(np.abs(M),axis=1);cost=np.maximum(0,L-1);used=np.zeros(m,dtype=np.bool_);parents=np.full(m,-1,dtype=np.int64);sgn=np.ones(m,dtype=np.int64);Q=[];G=M.copy()
 for _ in range(m):
    j=int(np.argmin(np.where(used,1000000000,cost)));used[j]=True;Q.append(j)
    k=int(parents[j]);
    if k>=0:G[j]=M[j]-sgn[j]*M[k]
    X=np.sum(np.abs(M-M[j]),axis=1);Y=np.sum(np.abs(M+M[j]),axis=1);better=np.minimum(X,Y);pick=(better<cost)&~used
    cost[pick]=better[pick];parents[pick]=j;sgn[pick]=np.where(X[pick]<=Y[pick],1,-1)
 n,A,D=cse(G)
 for j in Q:
    k=int(parents[j]);
    if k<0:continue
    prev=int(sgn[j])*D[k];cur=D[j]
    if not cur:D[j]=prev
    elif prev:A.append((cur,prev));D[j]=n+len(A)
 return n,A,D

def transpose(C):
 n,A,D=C;m=len(D);R=[[] for _ in range(n+len(A)+1)];B=[]
 for i,j in enumerate(D,1):
    if j:R[abs(j)].append(i if j>0 else -i)
 def agg(L):
    q=0
    for s in L:
        if q:B.append((q,s));q=m+len(B)
        else:q=s
    return q
 for i,(a,b) in reversed(list(enumerate(A,n+1))):
    g=agg(R[i]);
    if not g:continue
    for u in (a,b):R[abs(u)].append(g if u>0 else -g)
 return m,B,[agg(R[i]) for i in range(1,n+1)]

def check(A,C):
 n,H,Z=C;m,d=A.shape;assert d==n and len(Z)==m;R=[np.zeros(n,dtype=np.int64)]+list(np.eye(n,dtype=np.int64));
 def V(i):return R[i] if i>=0 else -R[-i]
 for u,v in H:
    assert u and v and max(abs(u),abs(v))<len(R);R.append(V(u)+V(v))
 B=np.array([V(u) for u in Z]);assert np.array_equal(A,B)

def compile(A):
 R=[]
 for n,f in [('direct-pairs',cse),('direct-forest-pairs',forest),('transpose-pairs',lambda T:transpose(cse(T.T))),('transpose-forest-pairs',lambda T:transpose(forest(T.T)))]:
    k=f(A);check(A,k);R.append((len(k[1]),n,k))
 return sorted(R,key=lambda q:(q[0],q[1]))

def main():
 p=argparse.ArgumentParser();p.add_argument('out',type=Path);p.add_argument('schemes',nargs='+',type=Path);a=p.parse_args();R=[]
 for q in a.schemes:
    d=json.loads(q.read_bytes());T=[np.array(d[k],dtype=np.int64) for k in 'uvw'];T[2]=T[2].T;m=d['m'];
    naive=sum(int(np.abs(w).sum())-len(w) for w in T);Y=[]
    for i,w in enumerate(T):
       V=compile(w);c,name,D=V[0];Y.append(dict(stage=i,method=name,additions=c,source_inputs=D[0],gates_signed_binary_adds=D[1],outputs_signed_refs=D[2],all_methods=[[k,n] for k,n,b in V]));
       print(q.name,i,Y[-1]['all_methods'],flush=True)
    Z=dict(source=str(q),multiplications=m,naive_direct_additions=naive,linear_additions=sum(x['additions'] for x in Y),stages=Y);R.append(Z)
 with a.out.open('x') as q:json.dump(dict(schemes=R,model='Every gate adds or subtracts two previous values; unary signs, aliases and zero are free. Integer scalar 2 is an explicit addition, and there are no other scalar-product gates. Each linear DAG is independently expanded to the identical integer factor matrix.'),q,separators=(',',':'));q.write('\n')
 print([{k:v for k,v in x.items() if not isinstance(v,list)} for x in R],flush=True)
if __name__=='__main__':main()
