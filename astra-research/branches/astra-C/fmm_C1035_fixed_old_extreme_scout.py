#!/usr/bin/env python3
"""Necessary cross-panel flattening test for climbing from the fixed Smirnov tape."""
import sys,itertools,collections,json
from pathlib import Path
p=int(sys.argv[1]);mode=int(sys.argv[2]) # growing on the opposite mode
assert mode in (0,1)
rr=[[int(x) for x in l.split()] for l in open(f'C-FMM-1034-init-p{p}.dat')][:11]
rows=[[x[:3]+x[4:8],x[9:17]][mode] for x in rr]
out=[x[-4:] for x in rr]
n=len(rows[0]); iv=[0]+[pow(i,-1,p) for i in range(1,p)]
def echelon(A,n,red=False):
    G=[];P=[]
    for y in A:
        z=list(y)
        for k,r in zip(P,G):
            if z[k]: f=z[k]; z=[(a-f*b)%p for a,b in zip(z,r)]
        if any(z):
            k=next(i for i,x in enumerate(z) if x); z=[x*iv[z[k]]%p for x in z]
            G.append(z);P.append(k)
    if red:
        for i in range(len(P)-1,-1,-1):
            for j in range(i):
                if G[j][P[i]]:
                    f=G[j][P[i]];G[j]=[(a-f*b)%p for a,b in zip(G[j],G[i])]
    return G,P
def proj(x,G,P):
    z=list(x)
    for k,r in zip(P,G):
        if z[k]:f=z[k];z=[(a-f*b)%p for a,b in zip(z,r)]
    return [v for i,v in enumerate(z) if i not in P]
def kernel(A,n):
    G,P=echelon(A,n,True); F=[i for i in range(n) if i not in P];K=[]
    for k in F:
        z=[0]*n;z[k]=1
        for i,j in enumerate(P):z[j]=-G[i][k]%p
        K.append(z)
    return K
def lines(k):
    for i in range(k):
        for zz in itertools.product(range(p),repeat=k-i-1):
            yield (0,)*i+(1,)+zz
def planes(k):
    for i,j in itertools.combinations(range(k),2):
        ii=[u for u in range(i+1,k) if u!=j]
        jj=list(range(j+1,k))
        for t in itertools.product(range(p),repeat=len(ii)+len(jj)):
            x=[0]*k;y=[0]*k;x[i]=1;y[j]=1
            for u,a in zip(ii,t):x[u]=a
            for u,a in zip(jj,t[len(ii):]):y[u]=a
            yield x,y
def matcombo(x,Z,dim):
    return [sum(a*b for a,b in zip(x,Zr))%p for Zr in zip(*Z)]
r=collections.Counter(); examples={}; hist=collections.Counter()
for l in lines(4):
    rlambda=1+int((l[0]*l[3]-l[1]*l[2])%p!=0)
    w=[sum(a*b for a,b in zip(l,c))%p for c in out]
    off=[i for i in range(11) if w[i]]; on=[i for i in range(11) if not w[i]]
    K=kernel(list(zip(*(rows[i] for i in off))),len(off));k0=len(K)
    hist[(rlambda,k0,len(on))]+=1
    if k0<rlambda:
        r[(rlambda,'off-rank reject')]+=1
        continue
    Q,P=echelon([rows[i] for i in on],n)
    E=[proj(rows[i],Q,P) for i in off]
    h=n-len(P)
    D=[]
    for z in K:
        D.append([sum(z[j]*E[j][a]*out[i][b]*iv[w[i]] for j,i in enumerate(off))%p for a in range(h) for b in range(4)])
    ok=False
    ray_first={};zero=None; first_nonzero=None
    for v in lines(k0):
        m=matcombo(v,D,4*h)
        cols=[[m[4*i+k] for i in range(h)] for k in range(4)]
        G,P=echelon(cols,h)
        if rlambda==1:
            if len(G)>2:continue
            verdict=[v]
        else:
            if len(G)>1:continue
            if not G:
                if zero is not None: verdict=[zero,v]
                elif first_nonzero is not None:verdict=[first_nonzero,v]
                else:zero=v;continue
            else:
                g=tuple(G[0])
                if zero is not None:verdict=[zero,v]
                elif g in ray_first:verdict=[ray_first[g],v]
                else:ray_first[g]=v;first_nonzero=v;continue
        ok=True
        examples.setdefault(rlambda,{'lambda':l,'on':on,'off':off,'kernel':K,'V':verdict})
        break
    r[(rlambda,'survives' if ok else 'cross-rank reject')]+=1
print(json.dumps({'p':p,'left_mode':mode,'counts':[[k[0],k[1],v]for k,v in sorted(r.items())],
                  'kernel_dim_counts':[[*k,v]for k,v in sorted(hist.items())],
                  'examples':examples},indent=2))
