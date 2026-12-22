#!/usr/bin/env python3
"""Compare physical one-coordinate restrictions of neighboring exact integral tapes."""
from materialize import *
from signed_uneven import stock
from pan_control import pan_pair,lift_pair
from square import kron
from fractions import Fraction
from itertools import product

def lita11():
    F=[];G=[]
    p=H/'public-11-rank872.npz'
    z=np.load(p,allow_pickle=False);r=872;n=121
    for k in 'uvw':
        s=z[k+'_indptr'];a=z[k+'_numerators'];b=z[k+'_denominators'];ind=z[k+'_indices']
        Y=np.zeros((r,n),dtype=np.int64);g=[]
        for t,(i,j) in enumerate(zip(s,s[1:])):
            scale=math.lcm(*b[i:j].tolist())
            M=[int(u)*(scale//int(v))for u,v in zip(a[i:j],b[i:j],strict=True)]
            d=math.gcd(*M);g.append(Fraction(d,scale))
            Y[t,ind[i:j]]=np.array([v//d for v in M],dtype=np.int64)
        F.append(Y.reshape(r,11,11));G.append(g)
    C=[x*y*z for x,y,z in zip(*G,strict=True)];assert all(x.denominator==1 for x in C)
    F[2]=F[2]*np.array([int(x)for x in C],dtype=np.int64)[:,None,None]
    from core import valid
    # Orientation is tested, then recorded; no input/output conventions are assumed.
    for q in (F,[F[0],F[1],F[2].transpose(0,2,1)],[F[0].transpose(0,2,1),F[1].transpose(0,2,1),F[2].transpose(0,2,1)]):
        try:valid(q,(11,)*3);return q,sh(p)
        except AssertionError:continue
    raise AssertionError('author orientation')

def public_dense(p):
    z=json.loads(p.read_bytes());n=z['n'][0];r=z['m']; assert z['n']==[n]*3 and not z['z2']
    assert all(type(u)is int for m in 'uvw'for t in z[m]for u in t)
    A=[np.array(z[k],dtype=np.int64).reshape(r,n,n)for k in 'uvw']
    A[2]=A[2].transpose(0,2,1)
    from core import valid
    valid(A,(n,)*3)
    return A,sh(p)

def pan_control(n,data):
    r=n//2
    if r==11:I,q=lita11()
    elif r==13:I,q=public_dense(LIB/'ZT/13x13x13_m1426_ZT.json')
    else:raise ValueError(n)
    S,s=square_source(2,data);J=pan_pair(r)
    L=[lift_pair([z[a]for z in S],[z[b]for z in S],J)for a,b in [(0,1),(2,3),(4,5)]]
    L.append(kron([u[6:7]for u in S],I))
    out=[np.concatenate(g)for g in zip(*L,strict=True)]
    F=[tuple(sparse(x)for x in R)for R in zip(*out,strict=True)]
    return F,dict(kind='published Pan uniform paired doubling',leaf=q,count=len(F))

def sparse(v):return {i:int(c)for i,c in enumerate(v.reshape(-1))if c}
def sw_plain(n):
    d=n//2+1;m,R,_=stock(d,tuple(((),())for i in range(3)))
    assert m==n
    X=fused(R)
    V=[tuple({(i%n)*n+i//n:q*v for i,v in t0}if a==2 else dict(t0)for a,t0 in enumerate(t))for q,t in X]
    return V,dict(kind='signed Pan7 original chart',count=len(V))
def masks(A,n):
    B=[[0 for k in range(n)]for j in range(n)]
    for i,t in enumerate(A):
        g=[0]*n
        for j in t:g[j//n]|=1<<(j%n)
        nz=[j for j in range(n)if g[j]]
        b=1<<i
        pre=[0]
        for j in nz:pre.append(pre[-1]|g[j])
        post=[0]
        for j in reversed(nz):post.append(post[-1]|g[j])
        al=pre[-1]
        if al.bit_count()==1:
            j=al.bit_length()-1
            for k in range(n):B[k][j]|=b
        for q,j in enumerate(nz):
            h=pre[q]|post[len(nz)-q-1]
            if not h:
                for k in range(n):B[j][k]|=b
            elif h.bit_count()==1:B[j][h.bit_length()-1]|=b
    return B

def crop(F,n,cut):
    t=n-1;U=[tuple(-1 if i==c else i if i<c else i-1 for i in range(n))for c in cut]
    o=[]
    for row in F:
        z=[]
        for T,(x,y) in zip(row,[(0,1),(1,2),(0,2)],strict=True):
            z.append({t*U[x][i//n]+U[y][i%n]:v for i,v in T.items()if U[x][i//n]>=0 and U[y][i%n]>=0})
        if all(z):o.append(tuple(z))
    return o

def representative(n,c):
    # Correlation by sign group and simultaneous coarse-label equality,
    # for the stock signed Pan7 chart (not for arbitrary asymmetric leaves).
    m=n//2;seen={};z=[]
    for t in c:
        h,i=divmod(t,m);sign=int(i<m//2)
        q=(sign,i)
        if q not in seen:seen[q]=len(seen)
        z.append((h,sign,seen[q]))
    return tuple(z)

def solve(n,F,meta):
    M,N,P=[masks([t[a]for t in F],n)for a in range(3)]
    samples=[(len(F)-(M[i][j]|N[j][k]|P[i][k]).bit_count(),(i,j,k))for i,j,k in product(range(n),repeat=3)]
    samples.sort()
    cho=[];seen=set()
    if meta['kind'].startswith('signed'):
        for r,q in samples:
            z=representative(n,q)
            if z not in seen:seen.add(z);cho.append((r,q))
    else:cho=samples[:40]
    # The complete zero-only comparison is cheap. Pair merge postpasses
    # are an additional finite top-ranked control.
    R=[];HIT=None
    for r,q in cho[:32]:
        g=crop(F,n,q);assert len(g)==r
        X=fused([(1,z)for z in g])
        k=len(X);R.append((r,q,k))
        if HIT is None or k<HIT[0]:HIT=k,q,X
    k,q,X=HIT
    Z=[tuple({i:q*v if a==2 else v for i,v in t0}for a,t0 in enumerate(t))for q,t in X]
    c=check(n-1,Z)
    print(n-1,k,samples[0],meta,flush=True)
    file=H/f'control-crop-{n-1}-m{k}.json.gz'
    obj=dict(n=n-1,rank=k,source=meta,zero_only_optimum=samples[0],chosen=q,all_axis_coordinate_subsets=len(samples),
             tested=R,exact=c,factors=[[[[i,v]for i,v in sorted(t.items())]for t in z]for z in Z])
    file.write_bytes(gzip.compress((json.dumps(obj,separators=(',',':'))+'\n').encode(),mtime=0))
    return dict(n=n-1,rank=k,source=meta,zero_only_optimum=samples[0],tested_merging=len(R),chosen=q,proof=c,file=file.name,sha256=sh(file))

def main():
    data=load();out=[]
    for n in list(map(int,sys.argv[1:]))or [20,22,24,26]:
        A,p=sw_plain(n)if n%4==0 else pan_control(n,data)
        out.append(solve(n,A,p))
    f=H/('crop-controls-'+('-'.join(str(z['n'])for z in out)+'.json'));f.write_text(json.dumps(out,indent=2)+'\n');print(f,sh(f),flush=True)
if __name__=='__main__':main()
