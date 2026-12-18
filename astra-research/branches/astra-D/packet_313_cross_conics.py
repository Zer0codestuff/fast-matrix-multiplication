"""Global plane-plane contact search on D13, with exact rank-one conic rebasings."""
from collections import Counter
from itertools import combinations,permutations,product
from pathlib import Path
from fractions import Fraction as Q
import json,math,sys
import numpy as np
from verify_tensor import read
from invariant_gauge import val3,norm

F=Path('FMM-D13-313-35-dirty-scheme.json');dims,T,_,_,sha=read(F)
T=[norm(f,w) for w,*f in T]
dirty=[j for j,(w,_) in enumerate(T) if val3(w)<0]
N=[dims[k]*dims[(k+1)%3] for k in range(3)]
A=[]
for ax,n in enumerate(N):
    G=[]
    for _,f in T:
        u=[0]*n
        for j,c in f[ax]:u[j]=c
        G.append(u)
    A.append(np.asarray(G,dtype=np.int64))
mod=65521

def smallscalar(M,u,v,i,j):
    d=int(u[i]*v[j]-u[j]*v[i])%mod
    p=((M[:,i]*v[j]-M[:,j]*v[i])*pow(d,-1,mod))%mod
    q=((u[i]*M[:,j]-u[j]*M[:,i])*pow(d,-1,mod))%mod
    return np.all((M-p[:,None]*u-q[:,None]*v)%mod==0,axis=1)

def pair_member(M,i,j):
    u,v=M[i],M[j]
    a=int(np.flatnonzero(u)[0])
    q=np.flatnonzero((u[a]*v-v[a]*u)%mod)
    if not len(q):return np.ones(len(M),dtype=bool)
    return smallscalar(M,u,v,a,int(q[0]))

def pp(u,v):
    u=list(map(int,u));v=list(map(int,v))
    i=next((k for k,a in enumerate(u) if a),None)
    if i is None:return
    q=next((j for j in range(len(u)) if u[i]*v[j]-u[j]*v[i]),None)
    if q is not None:return i,q

def project2(M):
    for i,j in combinations(range(len(M)),2):
        p=pp(M[i],M[j])
        if p:
            a,b=p;u=list(map(int,M[i]));v=list(map(int,M[j]));d=u[a]*v[b]-u[b]*v[a]
            for z0 in M:
                z=list(map(int,z0))
                x=z[a]*v[b]-z[b]*v[a]
                y=u[a]*z[b]-u[b]*z[a]
                if any(c*d!=x*e+y*f for c,e,f in zip(z,u,v)):
                    return 3,None
            return 2,p
    return 1,None

def norm_any(u):
    v=[Q(a) for a in u];d=math.lcm(*(x.denominator for x in v));z=[int(x*d) for x in v]
    g=math.gcd(*z)
    if not g:return Q(0),tuple(z)
    if next(x for x in z if x)<0:g=-g
    return Q(g,d),tuple(x//g for x in z)

def inside(d):
    while d%3==0:d//=3
    return d==1

def cost(U):
    valid=all(inside(x[0].denominator) for x in U)
    return sum(val3(w)<0 for w,*_ in U),-sum(min(0,val3(w)) for w,*_ in U),valid

def runmove(ax,ids,rat,U,V):
    if not any(rat):return
    iu=np.flatnonzero(np.any(U,axis=0));iv=np.flatnonzero(np.any(V,axis=0))
    J=[tuple(int(x) for x in g) for g in U[:,iu]];K=[tuple(int(x) for x in g) for g in V[:,iv]]
    NT=[sum(z*a*b for z,a,b in zip(rat,(g[i] for g in J),(g[j] for g in K))) for i,j in product(range(len(J[0])),range(len(K[0])))]
    t=next((i for i,v in enumerate(NT) if v),None)
    if t is None:return
    j0,k0=divmod(t,len(K[0]));w=NT[t]
    L=[NT[i*len(K[0])+k0] for i in range(len(J[0]))];R=NT[j0*len(K[0]):(j0+1)*len(K[0])]
    if any(v*w!=a*b for v,(a,b) in zip(NT,product(L,R))):return
    ca,aa=norm_any(L);cb,cc=norm_any(R);fac=ca*cb/w
    a=[0]*U.shape[1];c=[0]*V.shape[1]
    for k,y in zip(iu,aa):a[int(k)]=y
    for k,y in zip(iv,cc):c[int(k)]=y
    a=tuple(a);c=tuple(c)
    s=[v/fac for v in rat]
    axisA,axisC=(ax+1)%3,(ax+2)%3
    X=[tuple(T[j][0]*int(v) for v in A[ax][j]) for j in ids]
    for j,k in enumerate(ids):
        if not s[j]:continue
        X0=[u/s[j] for u in X[j]];Y=[]
        for i in range(3):
            old=[tuple(int(x) for x in A[p][ids[i]]) for p in range(3)]
            if i==j:
                z,X1=norm_any(X0);old[ax]=X1;old[axisA]=a;old[axisC]=c
            else:
                z,X1=norm_any(u-s[i]*v for u,v in zip(X[i],X0));old[ax]=X1
            if z:Y.append((z,*old))
        yield j,Y

def tri(ax,ids):
    a0,c0=(ax+1)%3,(ax+2)%3
    U=A[a0][list(ids)];V=A[c0][list(ids)]
    r,p=project2(U);s,q=project2(V)
    if r>2 or s>2:return
    H=[Q(j) for j in (-9,-4,-3,-2,-1,1,2,3,4,9)]+[Q(j,k) for k in (3,9) for j in (-4,-2,-1,1,2,4)]
    if r<2 or s<2:
        for i,j in combinations(range(3),2):
            for t in H:
                c=[Q(0)]*3;c[i]=Q(1);c[j]=t
                yield from runmove(ax,ids,c,U,V)
        return
    M=[np.outer(u[list(p)],v[list(q)]) for u,v in zip(U,V)]
    def det(X):return X[0][0]*X[1][1]-X[0][1]*X[1][0]
    D=lambda i,j: Q(int(det(M[i]+M[j])))
    Dt={(i,j):D(i,j) for i in range(3) for j in range(3)}
    used=set()
    for i,j,k in permutations(range(3)):
        for t in H:
            den=Dt[i,k]+t*Dt[j,k];num=-t*Dt[i,j]
            g=[Q(0)]*3;g[i]=Q(1);g[j]=t
            if not den:
                if num:continue
                g[k]=Q(1)
            else:g[k]=num/den
            z=next(y for y in g if y);g=tuple(y/z for y in g)
            if g in used:continue
            used.add(g)
            yield from runmove(ax,ids,g,U,V)

def encode(V):
    return [dict(w=str(w),factors=[[(k,v) for k,v in enumerate(x) if v] for x in L]) for w,*L in V]

def main(kind=2):
    K=set()
    orig=set(dirty)
    Al=[G%mod for G in A]
    pairs=combinations(dirty,2) if kind==2 else product(dirty,(j for j in range(len(T)) if j not in orig))
    for i,j in pairs:
        X=[pair_member(M,i,j) for M in Al]
        for ax in range(3):
            a,c=(ax+1)%3,(ax+2)%3
            for k0 in np.flatnonzero(X[a]&X[c]):
                k=int(k0)
                if k in (i,j):continue
                ids=tuple(sorted((i,j,k)))
                if sum(t in orig for t in ids)!=kind and kind==1:continue
                K.add((ax,ids))
    print('triads',len(K),flush=True)
    count=0;hist=Counter();obj=[]
    for ax,ids in sorted(K):
        old=cost([T[j] for j in ids])
        for h,U in tri(ax,ids):
            count+=1
            s=cost(U);hist[(s[0]-old[0],s[1]-old[1],s[2])]+=1
            if len(U)<3 or (s[:2]<old[:2] and s[-1]):
                o=dict(sha=sha,axis=ax,ids=ids,old=old,new=s,changed=h,replacement=encode(U))
                obj.append(o);print('improved',o,flush=True)
                Path(f'packet_313_cross_conics_{kind}_witnesses.json').write_text(json.dumps(obj,indent=2)+'\n')
    out=dict(sha=sha,triads=len(K),exact_moves=count,hist={str(k):v for k,v in hist.items()},wins=[{k:v for k,v in o.items() if k!='replacement'} for o in obj])
    Path(f'packet_313_cross_conics_{kind}_result.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out,flush=True)
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
