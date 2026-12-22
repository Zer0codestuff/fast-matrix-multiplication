#!/usr/bin/env python3
'''Exact ternary-field saturations of actual nonnative core banks; no integral claims.'''
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
from fractions import Fraction as Q
import argparse,json,time,random,z3
from fmm_a2171_joint_nonnative_cores_union import chart,embed
from fmm_a2039_KW_rational_conic_reduction import load


def add(a,b):
 x,y=a;u,v=b;w=~(x|y);z=~(u|v)
 return (x&z)|(w&u)|(y&v),(y&z)|(w&v)|(x&u)

def neg(a):return a[1],a[0]
def scale(a,s):return a if s==1 else neg(a)if s==2 else (0,0)
def mul(a,b):
 c=(0,0)
 for i in range(len(a)):c=add(c,scale(b[i],a[i]))
 return c

def value(x,j):return (x[0]>>j&1)+2*(x[1]>>j&1)
def ix(x):return ((x[0]|x[1])&-(x[0]|x[1])).bit_length()-1

def tcode(L):
 L=list(L)
 return sum((a==1)<<i for i,a in enumerate(L)),sum((a==2)<<i for i,a in enumerate(L))
def digits(V,n):return [value(V,i)for i in range(n)]
def outer(a,b,n):
 z,w=0,0
 x=a[0]|a[1]
 while x:
    h=x&-x;x^=h;i=h.bit_length()-1;u,v=scale(b,value(a,i));z|=u<<(n*i);w|=v<<(n*i)
 return z,w

def rot(x,k):return x[0]>>k,x[1]>>k

def segre(X,m,n):
 D=(1<<n)-1;E={}
 for a,b in X:
    u=outer(a,b,n)
    while any(u):
        h=ix(u);k=value(u,h)
        if h in E:u=add(u,scale(E[h],3-k))
        else:E[h]=scale(u,k);break
 M=[{h%n:rot(v,i*n)for h,v in sorted(E.items())if h//n==i}for i in range(m)];R=[];cnt=0
 def go(j,u,v,z):
    if j==m:
        assert not any(z);R.append((u,v));return
    U=M[j]
    for i in range(3):
        y=add(z,scale(v,i));b=((y[0]|y[1])&D)
        while b:
            h=(b&-b).bit_length()-1
            if h not in U:break
            y=add(y,scale(U[h],3-value(y,h)));b=(y[0]|y[1])&D
        if not b:go(j+1,(u[0]|((i==1)<<j),u[1]|((i==2)<<j)),v,rot(y,n))
 for i,R0 in enumerate(M):
    D0=[(0,0)]
    for v in R0.values():
        b=D0[:];D0.extend(add(x,v)for x in b);D0.extend(add(x,neg(v))for x in b)
    for v in D0[1:]:
        r=(v[0]&D,v[1]&D);assert any(r)
        if value(r,ix(r))!=1:continue
        cnt+=1;go(i+1,(1<<i,0),r,neg(rot(v,n)))
 assert len(R)==len(set(R));return sorted(R),cnt,len(E)

def spans(V):
 P={};L=[]
 for w in V:
    x=w;z=(0,0)
    while any(x):
        h=ix(x);c=value(x,h)
        if h in P:
            v,u=P[h];x=add(x,scale(v,3-c));z=add(z,scale(u,c))
        else:
            u=add((1<<len(L),0),neg(z));P[h]=scale(x,c),scale(u,c);L.append(w);break
 def co(v):
    u=(0,0)
    for h in sorted(P):
        x=value(v,h)
        if x:
            a,b=P[h];v=add(v,scale(a,3-x));u=add(u,scale(b,x))
    return u
 return co,L

def kernel(S):
 E={};L=[]
 for i,v in enumerate(S):
    y=v;z=(1<<i,0)
    while any(y):
        h=ix(y);c=value(y,h)
        if h in E:
            a,b=E[h];y=add(y,scale(a,3-c));z=add(z,scale(b,3-c));
        else:E[h]=scale(y,c),scale(z,c);break
    else:L.append(z)
 return L

def comp(L,n):
 J=[{i}for i in range(n)]
 for a,b in L:
    I=list(bit_indices(a|b));H=set.union(*(J[i]for i in I));
    for i in H:J[i]=H
 C=sorted(set(tuple(sorted(i))for i in J));return [(I,[Y for Y in L if set(bit_indices(Y[0]|Y[1])).intersection(I)])for I in C]

def bit_indices(x):
    while x:
        a=x&-x;x^=a;yield a.bit_length()-1

def score(W):return sum(any(z)for z in W)

def greedy(U,K,rng):
    T=U.copy();best=score(T);R=T.copy()
    for n in range(60):
        V=K[n]if n<len(K)else K[rng.randrange(len(K))];I=list(bit_indices(V[0]|V[1]));H=Counter(scale(neg(T[i]),value(V,i))for i in I);p,w=H.most_common(1)[0];gain=w-H[(0,0)]
        if not any(p)or gain<0 or gain==0 and rng.randrange(3):continue
        for i in I:T[i]=add(T[i],scale(p,value(V,i)))
        n0=score(T)
        if n0<best:best=n0;R=T.copy()
    return R

def solve(T,K,d,seconds):
    import subprocess
    n=len(K);P=[tcode([value(v,i)for v in K])for i in range(len(T))]
    H=Counter((k,neg(t))for k,t in zip(P,T));N=[len(H),n,len(T)-score(T)+1,2000000,int(1000*seconds)]
    for (a,b),c in H.items():N.extend((*a,*b,c))
    R=subprocess.run(['./FMM-A2189-ternary-joint26-rank-defect.bin'],input=' '.join(map(str,N))+'\n',text=True,capture_output=True,check=True)
    head,*rows=R.stdout.splitlines();info=list(map(int,head.split()))
    if info[0]!=2:return T,info
    A={}
    for w in rows:
        a,b,c,d=map(int,w.split());x,y=(a,b),(c,d)
        while any(x):
            j=(x[0]|x[1]).bit_length()-1;v=value(x,j)
            if j in A:r,s=A[j];x=add(x,scale(r,3-v));y=add(y,scale(s,3-v))
            else:A[j]=scale(x,v),scale(y,v);break
        else:assert not any(y)
    V=[]
    for x,w in zip(P,T):
        for j in sorted(A,reverse=True):
            v=value(x,j)
            if v:r,s=A[j];x=add(x,scale(r,3-v));w=add(w,scale(s,v))
        V.append(w)
    assert score(V)<score(T)
    return V,info

def full(G,d):
 T={}
 for f in G:
    for (i,u),(j,v),(k,w) in product(*[[(i,x)for i,x in enumerate(digits(t,l))if x]for t,l in zip(f,d)]):
        q=(i,j,k);c=(T.get(q,0)+u*v*w)%3
        if c:T[q]=c
        else:T.pop(q,None)
 return T

def rawq(x):
 a=Q(x);assert a.denominator%3;return a.numerator*pow(a.denominator,-1,3)%3

def main():
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',default='scan0');Q0=p.parse_args();u=time.monotonic();rng=random.Random(2187)
    src,F=next(load());Z=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'));assert src==Z[0]['source']==Z[1]['source'];F0=[[[Q(v.get(i,0))for i in range(36)]for v in t]for t in F];U=sorted(set(Z[0]['active']+Z[1]['active']));V=[[F0[i]for i in U]]
    for k,name in [(0,'FMM-A2166-alt23-scan0-r22-verified-Q.json'),(1,'FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json'),(1,'FMM-A2160-core17-param--2-1-exact.json')]:V.append([F0[i]for i in U if i not in set(Z[k]['active'])]+embed(chart(name),Z[k]['bases']))
    M=[[tuple(tcode(map(rawq,v))for v in t)for t in T]for T in V];A=[spans([t[h]for t in M[0]])for h in range(3)];d=[len(K)for f,K in A];G=[[[A[h][0](v[h])for h in range(3)]for v in T]for T in M];reft=full(G[0],d);assert all(full(T,d)==reft for T in G)
    best=26;O=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3;X=sorted({(t[a],t[b])for S in G for t in S});H,n0,k=segre(X,d[a],d[b]);
        W={x:[(0,0)]*len(G)for x in H}
        for i,T in enumerate(G):
            for t in T:
                x,y=t[a],t[b];assert any(x)and any(y)
                s=value(x,ix(x));r=value(y,ix(y));z=(scale(x,s),scale(y,r));W[z][i]=add(W[z][i],scale(t[h],s*r%3))
        P=[];T=[]
        for (x,y),Z0 in W.items():
            S=[None]*3;S[a]=x;S[b]=y;S[h]=Z0[0];T.append(S);P.append(Z0)
        L=kernel([outer(t[a],t[b],d[b])for t in T]);C=comp(L,len(T));R=[]
        for I,K0 in C:
            j=min(range(len(G)),key=lambda i:score([P[j][i]for j in I]));V0=[P[i][j]for i in I];s0=score(V0)
            K1=[tcode([value(v,i)for i in I])for v in K0];V1=greedy(V0,K1,rng)if K1 else V0
            state='trivial'if not K1 else 'greedy'
            if K1 and time.monotonic()-u+4<Q0.seconds:V1,state=solve(V1,K1,d[h],10)
            for i,v in zip(I,V1):T[i][h]=v
            R.append([len(I),len(K1),s0,score(V1),state])
        S=[v for v in T if all(map(any,v))];assert full(S,d)==reft;n=len(S);z=dict(axis=h,cols=k,explicit=len(X),segre=len(H),row_candidates=n0,width=n,stats=R);O.append(z);print(z,flush=True)
        if n<best:
            best=n;Path(f'FMM-A2189-{Q0.tag}-joint26-r{n}-verified-F3.json').write_text(json.dumps(dict(d=d,terms=[[digits(x,d[h])for h,x in enumerate(v)]for v in S],active=U,bases=[K for f,K in A]),separators=(',',':'))+'\n')
    Path(f'FMM-A2189-{Q0.tag}-joint26-ternary-field-result.json').write_text(json.dumps(dict(source=src,d=d,best=best,rows=O),indent=2)+'\n')
if __name__=='__main__':main()
