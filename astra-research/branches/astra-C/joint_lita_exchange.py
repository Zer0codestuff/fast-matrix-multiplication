"""Simultaneous exchanges in both pivot bases of the primary double LITA cut.
Search in a prime field with projected fingerprints; lift selected bases over Q exactly.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json, sys, math
import numpy as np
from lita_multi_cut import P, OLD, ref, square, pivots, scaled_inverse, magnitude, I64_MAX, Scheme
MOD=65521

def inv(M):
    n=len(M);W=np.column_stack((M,np.eye(n,dtype='int64')))%MOD
    for k in range(n):
        q=np.flatnonzero(W[k:,k]);assert len(q)
        q=int(q[0])+k;W[[k,q]]=W[[q,k]]
        w=W[k]*pow(int(W[k,k]),-1,MOD)%MOD
        W=(W-W[:,[k]]*w)%MOD;W[k]=w
    assert np.array_equal(W[:,:n],np.eye(n,dtype='int64'))
    return W[:,n:]

def bit(J): return sum(1<<int(i) for i in J)

def options(F,b,p,rng,limit=-1):
    H=F@rng.integers(0,MOD,(F.shape[1],5))%MOD
    C=b@inv(b[p])%MOD
    L=(H-C@H[p])%MOD
    zero=~L.any(axis=1);allz=bit(np.flatnonzero(zero));Z={allz:[(-1,-1)]}
    for k in range(len(p)):
        loss=bit(np.flatnonzero(zero&(C[:,k]!=0)))
        eligible=np.flatnonzero((~zero)&(C[:,k]!=0));cls=defaultdict(list)
        f=np.array([pow(int(C[i,k]),-1,MOD) for i in eligible],dtype='int64')
        Y=L[eligible]*f[:,None]%MOD
        for i,u in zip(eligible,Y):cls[tuple(u)].append(int(i))
        for g in cls.values():
            mask=(allz^loss)|bit(g)
            if limit>=0 and mask.bit_count()<allz.bit_count()-limit:continue
            v=Z.setdefault(mask,[])
            v.append((k,g[0]))
    return Z,allz

def lift(F,b,p):
    D,I=scaled_inverse(b[p]);
    assert len(p)*magnitude(I)*magnitude(F[p])<=I64_MAX
    z=I@F[p];assert D*magnitude(F)+len(p)*magnitude(b)*magnitude(z)<=I64_MAX
    return D*F-b@z,D

def normal(X):
    X=X.copy();G=np.gcd.reduce(X,axis=1);assert all(G>0)
    nz=np.argmax(X!=0,axis=1);g=G*np.sign(X[np.arange(len(X)),nz]);X//=g[:,None]
    return X,g

def merge(X,weights):
    while True:
        start=len(weights)
        for j in range(3):
            a,b=(j+1)%3,(j+2)%3;groups=defaultdict(list)
            for i,(u,v) in enumerate(zip(X[a],X[b])):groups[(u.tobytes(),v.tobytes())].append(i)
            if len(groups)==len(weights):continue
            kill=[]
            for g in groups.values():
                if len(g)<2:continue
                D=math.lcm(*(weights[i].denominator for i in g));i=g[0]
                z=sum((X[j][h].astype(object)*int(weights[h]*D) for h in g),np.zeros(X[j].shape[1],dtype=object))
                G=math.gcd(*map(int,z));kill.extend(g[1:]);
                if G:
                    S=next(q for q in z if q);G=G if S>0 else -G
                    V=np.array(z//G,dtype='int64');X[j][i]=V;weights[i]=Fraction(G,D)
                else:kill.append(i)
            if kill:
                root=np.ones(len(weights),dtype=bool);root[kill]=False
                X=[A[root] for A in X];weights=[w for w,q in zip(weights,root) if q]
        if len(weights)==start:return X,weights

def snapshot(S,bb,FF,p,q):
    n=S.shape[0];U,du=lift(FF[0],bb[0],p);W,dw=lift(FF[1],bb[1],q)
    keep=U.any(axis=1)&W.any(axis=1)
    V=S.factors[1].reshape(S.rank,-1)[keep];Y=W[keep].reshape(-1,n-2,n).transpose(0,2,1).reshape(keep.sum(),-1)
    X=[U[keep],V,Y];Xs=[];Gs=[]
    for T in X:
        U,G=normal(T);Xs.append(U);Gs.append(G)
    weights=[w*Fraction(int(g0)*int(g1)*int(g2),du*dw) for w,g0,g1,g2 in zip([w for w,k in zip(S.weights,keep) if k],*Gs)]
    Y,weights=merge(Xs,weights)
    return Scheme([Y[0].reshape(-1,n-2,n),Y[1].reshape(-1,n,n),Y[2].reshape(-1,n,n-2)],weights,np.arange(len(weights))),int(keep.sum())

def patch(b,op):
    i,j=op;c=b.copy()
    if i>=0:c[i]=j
    return c

def moves(AL,CL,n,T):
    # Keep every best deletion-mask pair plus a bounded tail of near-ties for exact merge scoring.
    baseline=0;good=defaultdict(list);mx=0;size=0;pref={}
    for a,c in product(AL,CL):
        k=(a|c).bit_count();mx=max(mx,k);size+=1
        if len(good[k])<T:good[k].append((a,c))
    return mx,size,good

def run(n,r=2,a0=0,steps=1,cap=150):
    d=n//2;S=square(ref,n);factors=S.factors;ps=list(map(list,pivots(n,r,a0)))
    Y=factors[0];Z=factors[2].transpose(0,2,1);cols=[i for i in range(n) if i not in (r,d+r)]
    bb=[Y[:,d+r,:],Z[:,r,:]]
    FF=[Y[:,cols,:].reshape(S.rank,-1),Z[:,cols,:].reshape(S.rank,-1)]
    G,b0=snapshot(S,bb,FF,*ps);base=G.rank
    assert b0==S.rank-16*d and base==b0-1,(n,base,b0)
    first=base;logs=[];example=None
    for step in range(steps):
        rng=np.random.default_rng(550407+step)
        (AL,AZ),(CL,CZ)=[options(F,b,P,rng) for F,b,P in zip(FF,bb,ps)]
        mx,total,se=moves(AL,CL,S.rank,cap)
        best=(base,None,None,None)
        tried=0
        for k in range(mx,max(mx-3,S.rank-base-4)-1,-1):
            pairs=se[k]
            for a,c in pairs:
                for p,q in product(AL[a][:3],CL[c][:3]):
                    P1=patch(ps[0],p);P2=patch(ps[1],q)
                    H,b1=snapshot(S,bb,FF,P1,P2); assert b1==S.rank-k,(p,q,k,b1)
                    tried+=1
                    if H.rank<best[0]:best=(H.rank,P1,P2,H)
                    if tried>=cap:break
                if tried>=cap:break
            if tried>=cap:break
        logs.append(dict(mask_choices=[len(AL),len(CL)],mask_pairs=total,max_zero_union=mx,exact_schemes=tried,current=base,best=best[0]))
        print(n,step,logs[-1],flush=True)
        if best[1] is None:break
        base,ps,example=best[0],[best[1],best[2]],best[3]
    if example:example.write(P/f'{n-2}x{n}x{n}_m{base}_joint_exchange_Q.txt.gz')
    return dict(n=n,primary=first,best=base,marks=[r,a0],pivots=ps,details=logs)

if __name__=='__main__':
    result=[run(int(n),steps=3,cap=90) for n in sys.argv[1:]]
    out=P/('C-FMM-12-joint-bases-'+'-'.join(sys.argv[1:])+'.json')
    with out.open('x') as f:json.dump(result,f,indent=2);f.write('\n')
