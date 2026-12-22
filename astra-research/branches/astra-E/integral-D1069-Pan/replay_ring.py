#!/usr/bin/env python3
"""Replay a compact chart as an executable M2(Z) program without a huge flat tensor."""
from compact_hybrid import *
import random
from collections import defaultdict

def mx(B,X):
    # Bound before every integer array multiplication (strict no wrapping).
    s=B.shape[-1]
    if s and B.size and X.size:
        assert int(abs(B).max())*int(abs(X).max())*s < 2**59
    return B@X
def batch2(X,Y):
    r=len(X)
    assert r==len(Y)and X.shape==(r,4)and Y.shape==(r,4)
    if r:assert int(abs(X).max())*int(abs(Y).max())*2 < 2**58
    a,b,c,d=X.T;e,f,g,h=Y.T
    return np.stack((a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h),axis=1)
def dense_sparse(F,sizes):
    out=[]
    for j,w in enumerate(sizes):
        A=np.zeros((len(F),w),dtype=np.int64)
        for h,z in enumerate(F):
            for i,c in z[j].items():A[h,i]=c
        out.append(A)
    return out

def run(filename):
    info=json.loads(gzip.decompress(filename.read_bytes()));n=tuple(info['shape'])
    J=tuple(tuple(tuple(s)for s in x)for x in info['configuration'])
    layout=tuple(zip(*(spec(a,x)for a,x in enumerate(J))))
    raw=[];sh=[]
    for t,X in enumerate(info['chart_coefficients']):
        s,z,m=rawmaps(J,t,layout)
        assert tuple(X['shape'])==s and m==n
        assert [hashlib.sha256(u.astype('<i8',copy=False).tobytes()).hexdigest()for u in z]==X['checksums']
        raw.append([x.reshape(x.shape[0]*x.shape[1],-1)for x in z]);sh.append(s)
    C,K=load_prices(48);D={}
    for s in sorted(set(sh)):
        F,p=simple(s,C,K);D[s]=[t.reshape(len(t),-1)for t in F]
    P=[]
    for q in info['paired_edges']:
        i,j=q['i'],q['j']
        o=q['local_coefficients']['overlap']
        F,A=verify_pair(sh[i],sh[j],o)
        w=[x*y+u*v for (x,y),(u,v)in zip(dims(sh[i]),dims(sh[j]))]
        M=dense_sparse(A,w)
        P.append((i,j,M))
    rng=random.Random(1069)
    for it in range(3):
        A,B=[np.array([[rng.randrange(-2,3)for _ in range(4)]for i in range(math.prod(s))],dtype=np.int64)for s in dims(n)[:2]]
        outf=np.zeros((n[0]*n[2],4),dtype=np.int64)
        mask=set()
        L=[(mx(X,A),mx(Y,B))for X,Y,Z in raw]
        for i,j,z in P:
            A0,B0=zip(L[i],L[j],strict=True);a,b,c=z
            Q=batch2(mx(a,np.concatenate(A0)),mx(b,np.concatenate(B0)))
            Q=mx(c.T,Q)
            q=len(raw[i][2]);u=mx(raw[i][2].T,Q[:q]);v=mx(raw[j][2].T,Q[q:])
            assert max(int(abs(u).max()),int(abs(v).max()))<2**54
            outf+=u+v;mask.update((i,j))
        for i,s in enumerate(sh):
            if i in mask:continue
            u,v=L[i];a,b,c=D[s];Q=batch2(mx(a,u),mx(b,v))
            u=mx(raw[i][2].T,mx(c.T,Q))
            assert int(abs(u).max())<2**54
            outf+=u
        i,j,k=n
        want=np.zeros_like(outf)
        for q in range(j):
            X=np.repeat(A[q::j],k,axis=0);Y=np.tile(B[q*k:(q+1)*k],(i,1))
            want+=batch2(X,Y)
        assert np.array_equal(want,outf)
    return dict(file=filename.name,SHA=hashlib.sha256(filename.read_bytes()).hexdigest(),shape=n,ring='M2(Z)',fixtures=3,ordered_scalar_outputs=12*n[0]*n[2],
        raw_chart_leg_pins_reproduced=144,paired_native_blocks=len(P),zero=True)
if __name__=='__main__':
    Q=[run(H/name)for name in sys.argv[1:]]
    print(json.dumps(Q,indent=2))
