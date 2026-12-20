"""Pure-family versus mixed tangent directions in each of 42 exact tensor Segre residues."""
import collections,itertools,json,math
from pathlib import Path
import numpy as np
import flint,sympy as sp
Z=json.load(open('FMM-A1163-merged-saturated-segre-bank-1.json'));G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
assert G['F2_complete'] and G['F4_complete']
A0=[tuple(u)for u,v in Z['bank']];B0=[tuple(v)for u,v in Z['bank']];d,e=len(A0[0]),len(B0[0])
def bits(x):
    while x:
        z=x&-x;yield z.bit_length()-1;x^=z
def mask(V):return sum(1<<j for j in V)
def b2(V):return mask(i for i,x in enumerate(V)if x%2)
def pair(u,v):return sum(v<<(e*p)for p in bits(u))
def gf2(V):
    B={};K=[]
    for j,x in enumerate(V):
        y=1<<j
        while x:
            k=x.bit_length()-1
            if k not in B:B[k]=(x,y);break
            u,v=B[k];x^=u;y^=v
        if not x:K.append(y)
    return B,K
def cover(x,B):
    y=0
    while x:
        k=x.bit_length()-1
        if k not in B:return None
        u,v=B[k];x^=u;y^=v
    return y
def sat(S,z):
    S=list(S);out=[]
    while S:
        _,K=gf2([b2(x)for x in S])
        if not K:break
        j=list(bits(K[0]));t=j[-1];w=tuple(sum(S[i][k]for i in j)for k in range(z));assert any(w) and all(x%2==0 for x in w)
        S[t]=tuple(x//2 for x in w);out.append((j,t));assert len(out)<=100
    return S,out
def allxor(K):
    X=[0]
    for v in K:X+=[x^v for x in X]
    return X
N=np.array(G['annihilator'],dtype=np.int64).reshape(-1,d,e)
S=[tuple(x)for x in G['lattice_basis']];Rows,_=gf2([b2(s)for s in S]);assert len(Rows)==G['paired_rank']
def rem(x):
    for k in sorted(Rows,reverse=True):
        if x>>k&1:x^=Rows[k][0]
    return x
P=collections.defaultdict(list)
for u,v in zip(A0,B0):P[b2(u),b2(v)].append((u,v))
def pure(u,v):
    U=np.einsum('tij,j->ti',N,np.array(v,dtype=np.int64));V=np.einsum('tij,i->tj',N,np.array(u,dtype=np.int64))
    p,q=next(bits(b2(u))),next(bits(b2(v)))
    P0=[i for i in range(d)if i!=p];Q0=[i for i in range(e)if i!=q]
    B,r=flint.fmpz_mat(U[:,P0].tolist()).nullspace();C,s=flint.fmpz_mat(V[:,Q0].tolist()).nullspace()
    BB,bs=sat([tuple(int(B[i,j])for i in range(B.nrows()))for j in range(r)],len(P0))
    CC,cs=sat([tuple(int(C[i,j])for i in range(C.nrows()))for j in range(s)],len(Q0))
    def fill(a,p,z):
        return tuple(a[:p])+(0,)+tuple(a[p:])
    BB=[fill(x,p,d)for x in BB];CC=[fill(x,q,e)for x in CC]
    assert all(not np.any(U@np.array(x,dtype=np.int64))for x in BB)
    assert all(not np.any(V@np.array(x,dtype=np.int64))for x in CC)
    return p,q,U,V,BB,CC,bs,cs
out=[];counts=collections.Counter()
for f in G['certificate']:
    u0,v0=f['u'],f['v'];assert (u0,v0)in P
    candidates=[]
    data=P[u0,v0]
    for u,v in data:
        assert not np.any(np.einsum('tij,i,j->t',N,np.array(u),np.array(v),optimize=True))
        c=pure(u,v)
        candidates.append((len(c[4])+len(c[5]),sum(abs(z)for p in (u,v)for z in p),u,v,c))
    _,_,u,v,c=min(candidates,key=lambda x:(-x[0],x[1]))
    p,q,M,U,A,B,a0,b0=c
    I=[(0,j)for j in range(d)if j!=p]+[(1,j)for j in range(e)if j!=q]
    cols=[rem(pair(1<<i,v0)if side==0 else pair(u0,1<<i))for side,i in I]
    J,K=gf2(cols);assert len(K)==f['kernel_dim']
    A1=list(map(b2,A));B1=list(map(b2,B));assert len(A1)+len(B1)<=len(K)
    for x in A1:assert rem(pair(x,v0))==0
    for y in B1:assert rem(pair(u0,y))==0
    cross=[(x,y)for x,y in itertools.product(allxor(A1)[1:],allxor(B1)[1:])if cover(rem(pair(x,y)),J)is not None]
    k=f['kernel_dim'];pure_cert=(len(A1)+len(B1)==k and not cross)
    counts['pure_certified']+=pure_cert;counts['mixed_linear_tangent']+=int(len(A1)+len(B1)<k)
    counts['pure_tangent_but_cross_possible']+=int(len(A1)+len(B1)==k and bool(cross))
    r=dict(residue=[u0,v0],center=[u,v],pivots=[p,q],pure_dimensions=[len(A),len(B)],full_tangent_dimension=k,
           bounded_exact_pure_families=pure_cert,mixed_cross_survivors=cross,
           all_center_pure_dims=[[list(u),list(v),len(c[4]),len(c[5])] for _,_,u,v,c in candidates],
           left_pure_basis=A,right_pure_basis=B,left_saturation=a0,right_saturation=b0)
    out.append(r)
print(dict(counts),flush=True)
d0=dict(helpers=Z['helpers'],side=1,F2_residues=len(out),counts=dict(counts),fibres=out)
with Path('FMM-A1172-all-center-pure-family-certificate.json').open('x')as file:json.dump(d0,file,separators=(',',':'));file.write(chr(10))
