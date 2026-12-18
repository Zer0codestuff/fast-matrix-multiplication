"""Small-format exact integer restrictions by compatible left/right null lines."""
from pathlib import Path
from itertools import product,combinations
from math import gcd
from collections import defaultdict, Counter
import argparse, json
from verify_tensor import read,check

def primitive(v):
    g=gcd(*v)
    if not g:return tuple(v),0
    if next(x for x in v if x)<0:g=-g
    return tuple(x//g for x in v),g

def linc(A,m,n,h):
    if h:A=tuple(A[i*n+j] for j in range(n)for i in range(m));m,n=n,m
    p=next((x for x in range(n) if any(A[i*n+x]for i in range(m))),None)
    if p is None:return None
    v=primitive([A[i*n+p]for i in range(m)])[0]
    k=next(i for i in range(m)if v[i])
    if any(v[k]*A[i*n+j]!=v[i]*A[k*n+j] for i,j in product(range(m),range(n))):return None
    return v

def eg(a,b):
    if not b:return (abs(a),1 if a>=0 else -1,0)
    d,p,q=eg(b,a%b);return d,q,p-(a//b)*q

def frame(u,v):
    n=len(u);F=[list(int(i==j)for j in range(n))for i in range(n)];G=[w.copy() for w in F]
    w=list(u)
    for k in range(1,n):
        if not w[k]:continue
        g,s,t=eg(w[0],w[k]);q,r=-w[k]//g,w[0]//g
        f0=F[0].copy();fk=F[k].copy()
        F[0]=[s*x+t*y for x,y in zip(f0,fk)];F[k]=[q*x+r*y for x,y in zip(f0,fk)]
        for row in G:
            x,y=row[0],row[k]
            row[0],row[k]=r*x-q*y,-t*x+s*y
        w[0],w[k]=g,0
    if w[0]==-1:
       F[0]=[-x for x in F[0]]
       for row in G:row[0]=-row[0]
       w[0]=1
    assert w==[1]+[0]*(n-1)
    K=F[1:];M=[[G[i][j]-u[i]*sum(v[k]*G[k][j]for k in range(n))for j in range(1,n)]for i in range(n)]
    assert all(sum(x*y for x,y in zip(k,u))==0 for k in K)
    assert all(sum(v[i]*M[i][j]for i in range(n))==0 for j in range(n-1))
    assert all(sum(K[i][k]*M[k][j]for k in range(n))==int(i==j)for i,j in product(range(n-1),repeat=2))
    return K,M

def restrict(T,N,h,u,v):
    p=(h-1)%3;a,b,c=N[h],N[(h+1)%3],N[p]
    K,M=frame(u,v)
    R=[]
    for w in T:
        X=list(w)
        L=[sum(K[i][k]*w[h][k*b+j]for k in range(a))for i,j in product(range(a-1),range(b))]
        if not any(L):continue
        Y=[sum(w[p][i*a+k]*M[k][j]for k in range(a))for i,j in product(range(c),range(a-1))]
        if not any(Y):continue
        X[h]=tuple(L);X[p]=tuple(Y);R.append(tuple(X))
    return R

def merge(T):
    T=list(T)
    while True:
        rep={}
        for i,t in enumerate(T):
            V=[primitive(v)for v in t]
            for a in range(3):
                x,y=(a+1)%3,(a+2)%3;q=(a,V[x][0],V[y][0]);C=V[x][1]*V[y][1]
                if q not in rep:rep[q]=(i,C);continue
                j,D=rep[q]
                w=tuple(C*g+D*h for g,h in zip(t[a],T[j][a]))
                z=list(t);z[x],z[y],z[a]=q[1],q[2],w
                T.pop(i);T.pop(j)
                if any(w):T.append(tuple(z))
                break
            else:continue
            break
        else:return T

def verify(P,N):
    C=dict(n=N,m=len(P),**{h:[list(x[i])for x in P]for i,h in enumerate('uvw')})
    F=Path('restriction_scout_internal_tmp.json');F.write_text(json.dumps(C))
    sh,T,*_=read(F);Q=check(sh,T,'Z')
    assert Q['active_products']==len(P) and Q['violations']==0
    return C,Q

def indata(f):
    m=json.loads(f.read_bytes());return tuple(m['n']),list(zip(*[m[h]for h in 'uvw']))

def run(opt):
    O=[]
    for name in opt.inputs:
        N,T0=indata(name);T=list(tuple(tuple(v)for v in x)for x in T0)
        KS=[]
        for h in range(3):
            p=(h-1)%3;n=N[h]
            S=defaultdict(set);R=defaultdict(set)
            for i,t in enumerate(T):
                x=linc(t[h],n,N[(h+1)%3],False);y=linc(t[p],N[p],n,True)
                if x:S[x].add(i)
                if y:R[y].add(i)
            unit={tuple(int(k==i)for k in range(n))for i in range(n)}
            H=list({**S,**{x:set()for x in unit-set(S)}})
            G=list({**R,**{x:set()for x in unit-set(R)}})
            X=[]
            for u,v in product(H,G):
                d=sum(x*y for x,y in zip(u,v))
                if abs(d)!=1:continue
                drop=len(S[u]|R[v]);X.append((drop,u,tuple(d*x for x in v),len(S[u]),len(R[v])))
            print(name.name,h,'compatible',len(X),'source lines',len(H),len(G),'max deletion',max(z[0]for z in X),flush=True)
            W=[]
            for j,(drop,u,v,l,r) in enumerate(sorted(X,reverse=True)):
                if j>=opt.keep:break
                P=restrict(T,N,h,u,v);assert len(P)==len(T)-drop
                Q=merge(P)
                W.append((len(Q),-drop,u,v,l,r))
            sc=sorted(W);b,dd,u,v,l,r=sc[0]
            print(name.name,h,'best after merge',b,'raw',len(T)+dd,'one-leg scores',sorted(Counter(x[0]for x in W).items()),flush=True)
            P=merge(restrict(T,N,h,u,v));sh=list(N);sh[h]-=1
            C,M=verify(P,sh)
            out=opt.output.with_name(f'{opt.output.stem}_{name.stem}_{h}_{b}.json');out.write_text(json.dumps(C,separators=(',',':'))+'\n')
            KS.append(dict(axis=h,compatible=len(X),maximum_deaths=max(z[0]for z in X),searched=len(W),best_rank=b,shape=sh,chosen_u=u,chosen_v=v,raw_deaths=-dd,arbitrary_exact=M,scheme=out.name))
        O.append(dict(input=str(name),results=KS))
    opt.output.write_text(json.dumps(O,indent=2)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('output',type=Path);p.add_argument('inputs',type=Path,nargs='+');p.add_argument('--keep',type=int,default=128)
    run(p.parse_args())
