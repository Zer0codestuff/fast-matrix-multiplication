"""Exact math: enumerate two-local rank-one sections in the merged rational paired space."""
import argparse,collections,itertools,json,math,random,time
from pathlib import Path
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--ax',type=int,default=1)
p.add_argument('--variants',type=int,default=512);p.add_argument('--tag',required=True);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
Z=json.load(open(f'FMM-A1111-expanded-cross-packet-bank-{a.ax}.json'));A=[tuple(u)for u,v in Z['bank']];B=[tuple(v)for u,v in Z['bank']];d,e=len(A[0]),len(B[0])
def bits(x):
    while x:
        z=x&-x;yield z.bit_length()-1;x^=z
def mask(V):return sum(1<<j for j in V)
def pair(u,v):return sum(v<<(e*p)for p in bits(u))
def bitpair(V,p):return (mask(i for i,x in enumerate(V)if x&1),mask(i for i,x in enumerate(V)if x&2))
def outer4(u,v):
    x,y=u;z,w=v
    return pair(x,z),pair(x,w)^pair(y,z)
def sum4(u,v):
    x,y=u;z,w=v
    return x^z,y^w^(x&z)
def mul4(v,p):
    x,y=v
    if p==0:return 0,0
    if p==1:return x,y
    if p==2:return 0,x
    return x,x^y
def digit4(v,k):return (v[0]>>k&1)+2*(v[1]>>k&1)
def m4(V):
    B0={}
    for x in V:
        for k,v in sorted(B0.items(),reverse=True):
            if (c:=digit4(x,k)):x=sum4(x,mul4(v,(-c)%4))
        assert x[0]
        z=x[0].bit_length()-1;B0[z]=mul4(x,digit4(x,z))
    return tuple(sorted(B0.items(),reverse=True))
def gf2(V):
    B0={};K=[]
    for j,x in enumerate(V):
        y=1<<j
        while x:
            k=x.bit_length()-1
            if k not in B0:B0[k]=(x,y);break
            u,v=B0[k];x^=u;y^=v
        if not x:K.append(y)
    return B0,K
def cover(x,B0):
    y=0
    while x:
        k=x.bit_length()-1
        if k not in B0:return None
        u,v=B0[k];x^=u;y^=v
    return y
P0=sp.Matrix.hstack(*[(sp.Matrix(u)*sp.Matrix(v).T).reshape(d*e,1)for u,v in zip(A,B)])
I=list(P0.rref()[1]);S=[tuple(map(int,P0[:,i]))for i in I];r=len(S)
sat=[]
while 1:
    _,K=gf2([bitpair(z,4)[0]for z in S])
    if not K:break
    mask0=K[0];J=list(bits(mask0));j=J[-1]
    T=tuple(sum(S[j][k]for j in J)for k in range(d*e));assert all(not(t&1)for t in T) and any(T)
    S[j]=tuple(t//2 for t in T);sat.append((J,j));assert len(sat)<=100
R4=m4(bitpair(z,4)for z in S)
P=mask(k for k,v in R4);R2={k:v[0]for k,v in R4}
def rem4(v):
    for k,u in R4:
        if v[0]>>k&1:v=sum4(v,mul4(u,3))
    for k,u in R4:
        if v[1]>>k&1:v=sum4(v,mul4(u,2))
    return v
assert all(rem4(outer4(bitpair(u,4),bitpair(v,4)))==(0,0)for u,v in zip(A,B))
def rem2(x):
    Q=x&P
    while Q:
        k=Q.bit_length()-1;x^=R2[k];Q=x&P
    return x
def allxor(K):
    X=[0]
    for v in K:X+=[x^v for x in X]
    return X
EC=[[rem2(pair(1<<i,1<<j))for j in range(e)]for i in range(d)]
points=[];w0=[0]*e;g0=0
for i in range(1,1<<d):
    if i%1024==0 and time.monotonic()>deadline:break
    g=i^(i>>1);j=(g^g0).bit_length()-1;g0=g
    w0=[u^v for u,v in zip(w0,EC[j])]
    B0,K=gf2(w0)
    if K:
        points.extend((g,h)for h in allxor(K)if h)
else:i=(1<<d)
completeF2=i==1<<d
native={(bitpair(u,4)[0],bitpair(v,4)[0])for u,v in zip(A,B)}
print('SATURATION',d,e,r,len(sat),'F2',len(points),'bank_residues',len(native),'complete',completeF2,flush=True)
C0=sp.Matrix(S);N0=C0.nullspace()
N=[]
for z in N0:
    D=math.lcm(*(int(sp.denom(x))for x in z));N.append([int(D*x)for x in z])
NM=np.array(N,dtype=np.int64).reshape(-1,d,e)
assert max(abs(int(x))for x in NM.reshape(-1))<2**28
known=set(zip(A,B));K0=set();extra=[];cert=[];counts=collections.Counter();visited_u=set();visited_v=set()
def prim(V):
    g=math.gcd(*V)
    if next(x for x in V if x)<0:g=-g
    return tuple(x//g for x in V)
def signed(l,h,x):
    return tuple(((-1 if h>>i&1 else 1)if l>>i&1 else (2 if h>>i&1 else 0))for i in range(x))
def exact_side(v,a0):
    h=a0
    Y=visited_u if h==0 else visited_v
    if v in Y:return
    Y.add(v);counts['exact_side_trials']+=1
    M=np.einsum('tij,i->tj',NM,np.array(v,dtype=np.int64))if h==0 else np.einsum('tij,j->ti',NM,np.array(v,dtype=np.int64))
    p=103;k=M.shape[1];r=flint.nmod_mat((M%p).tolist(),p).rank()
    if r==k:return
    S,n=flint.fmpz_mat(M.tolist()).nullspace()
    V=[prim([int(S[i,j])for i in range(k)])for j in range(n)]
    if not V:return
    counts['positive_side_trials']+=1
    V+= [prim([int(x+sg*y)for x,y in zip(u,w)])for u,w in itertools.combinations(V,2)for sg in (-1,1)]
    for w in V:
        a0,b=(v,w)if h==0 else (w,v)
        z=(prim(a0),prim(b))
        if z in known or z in K0:continue
        X=np.array(z[0],dtype=np.int64);Y0=np.array(z[1],dtype=np.int64)
        assert not np.any(np.einsum('tij,i,j->t',NM,X,Y0,optimize=True))
        K0.add(z);extra.append(z)
order=sorted(points,key=lambda z:(z in native, (z[0].bit_count()+z[1].bit_count()),z))
for u,v in order:
    if time.monotonic()>deadline:break
    pu,pv=next(bits(u)),next(bits(v));IX=[(0,j)for j in range(d)if j!=pu]+[(1,j)for j in range(e)if j!=pv]
    F=[rem2(pair(1<<j,v)if q==0 else pair(u,1<<j))for q,j in IX]
    B0,K=gf2(F);l,h=rem4((pair(u,v),0));assert not l
    b=cover(h,B0);counts['F4_checked']+=1
    r0=dict(u=u,v=v,kernel_dim=len(K),has_lift=b is not None,bank_residue=(u,v)in native)
    cert.append(r0)
    if b is None:continue
    counts['F4_survive']+=1
    if len(K)<=12:X=[b^x for x in allxor(K)]
    else:X=[b,b^K[0]]+[b^x for x in K[1:]]
    if len(X)>a.variants:rng.shuffle(X);X=X[:a.variants]
    for x in X:
        if time.monotonic()>deadline:break
        Y0=mask(j for i,(q,j)in enumerate(IX)if q==0 and x>>i&1)
        Y1=mask(j for i,(q,j)in enumerate(IX)if q==1 and x>>i&1)
        exact_side(signed(u,Y0,d),0);exact_side(signed(v,Y1,e),1)
        for k in bits(Y0&~u):exact_side(tuple(-s if i==k else s for i,s in enumerate(signed(u,Y0,d))),0)
        for k in bits(Y1&~v):exact_side(tuple(-s if i==k else s for i,s in enumerate(signed(v,Y1,e))),1)
d0=dict(helpers=Z['helpers'],side=a.ax,paired_rank=r,saturation_steps=sat,lattice_basis=S,annihilator=N,F2_points=len(points),
        F2_complete=completeF2,bank_residues=len(native),counts=dict(counts),F4_complete=len(cert)==len(points) and completeF2,
        certificate=cert,new_exact_dyads=extra)
with Path(f'FMM-A1162-saturated-segre-{a.ax}-{a.tag}.json').open('x')as file:json.dump(d0,file,separators=(',',':'));file.write(chr(10))
print({k:v for k,v in d0.items()if k not in ('lattice_basis','annihilator','certificate','new_exact_dyads')},'new',len(extra),flush=True)
