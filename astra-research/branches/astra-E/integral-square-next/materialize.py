#!/usr/bin/env python3
"""Build a physical ragged Pan tape from a pinned recipe and replay every Brent coefficient."""
from ragged_pan import *
from collections import defaultdict
import gzip,subprocess
from itertools import product
from pathlib import Path
H=Path(__file__).resolve().parent
S=H.parent/'integral-square'
sys.path.insert(0,str(S))
from square import kron,source as square_source
from signed_uneven import fused
LIB=H.parents[3]/'.local/ref/FastMatrixMultiplication/schemes/results'
PATHS={
 (9,9,10):('ZT/9x9x10_m537_ZT.json',537),
 (9,10,10):('ZT/9x10x10_m597_ZT.json',597),
 (9,9,12):('ZT/9x9x12_m626_ZT.json',626),
 (9,12,12):('ZT/9x12x12_m810_ZT.json',810),
 (11,11,12):('ZT/11x11x12_m936_ZT.json',936),
 (11,12,12):('Z/11x12x12_m991_Z.json',991),
 (9,9,9):('ZT/9x9x9_m486_ZT.json',486),
}
def leaf(s,data):
    if s in ((10,)*3,(12,)*3):
        if s[0]==10:
            A,pa=square_source(2,data);B,pb=square_source(5,data)
            return kron(A,B),dict(a=pa,b=pb,kind='integer Kronecker')
        return square_source(12,data)
    label,r=PATHS[tuple(sorted(s))]
    p=LIB/label;j=json.loads(p.read_bytes());q=tuple(j['n'])
    assert j['m']==r and not j['z2'] and sorted(q)==sorted(s)
    assert all(type(u)is int for m in 'uvw'for t in j[m]for u in t)
    a,b,c=q
    L=[np.array(j['u'],dtype=np.int64).reshape(r,a,b),np.array(j['v'],dtype=np.int64).reshape(r,b,c),
       np.array(j['w'],dtype=np.int64).reshape(r,c,a).transpose(0,2,1)]
    return orient(L,q,s),dict(file=label,sha256=sh(p))
def add(*xs):
    o=defaultdict(int)
    for x in xs:
        for i,c in x.items():o[i]+=c
    return {i:c for i,c in o.items()if c}
def neg(x):return {i:-c for i,c in x.items()}
def coef(n,A,w,s):
    R=[];T=[np.concatenate([[0],np.cumsum(x)])for x in w]
    A1=[(0,1),(1,2),(0,2)]
    for j,(a,b) in enumerate(A1):
        m,k=s[a],s[b];C={}
        for i,l in product(range(m),range(k)):
            p={int(n*(T[a][h]+i)+T[b][g]+l):int(A[j][h,g])
               for h,g in product(range(len(w[a])),range(len(w[b])))if i<w[a][h] and l<w[b][g] and A[j][h,g]}
            C[i,l]=p
        R.append(C)
    return R
def ordinary(F,L):
    Out=[]
    for i in range(len(L[0])):
        Z=[]
        for a,z in enumerate(L):
            v=defaultdict(int)
            for x,y in F[a]:
                c=int(z[i,x,y])
                if c:
                    for j,k in F[a][x,y].items():v[j]+=c*k
            Z.append({j:k for j,k in v.items()if k})
        Out.append(tuple(Z))
    return Out
def assignment(x,y,f,flip=(False,)*3):
    I=[]
    for a,(u,v,o) in enumerate(zip(x,y,f,strict=True)):
        J=[]
        known=u+v-o
        perm=list(range(v))
        if v>1 and flip[a]:perm[0],perm[-1]=perm[-1],perm[0]
        for j in range(known):
            J.append((j if j<u else None,perm[j-u+o] if j>=u-o else None))
        I.append(J)
    return I
def Tcond(U,V,W):return bool(U and V and W)
def pair_terms(x,y,F,G,o,flip=(False,False,False)):
    I,J,K=assignment(x,(y[2],y[0],y[1]),o,flip)
    A={(i,j):F[0].get((a,b),{})for i,(a,_)in enumerate(I)for j,(b,_)in enumerate(J)}
    B={(j,k):F[1].get((b,c),{})for j,(b,_)in enumerate(J)for k,(c,_)in enumerate(K)}
    C={(i,k):F[2].get((a,c),{})for i,(a,_)in enumerate(I)for k,(c,_)in enumerate(K)}
    U={(j,k):G[0].get((b,c),{})for j,(_,b)in enumerate(J)for k,(_,c)in enumerate(K)}
    V={(k,i):G[1].get((c,a),{})for k,(_,c)in enumerate(K)for i,(_,a)in enumerate(I)}
    W={(j,i):G[2].get((b,a),{})for j,(_,b)in enumerate(J)for i,(_,a)in enumerate(I)}
    X,Y,Z=[range(len(v))for v in (I,J,K)]
    terms=[]
    for i,j,k in product(X,Y,Z):
        terms.append((add(A[i,j],U[j,k]),add(B[j,k],V[k,i]),add(C[i,k],W[j,i])))
    for k,i in product(Z,X):
        terms.append((add(*(add(A[i,j],U[j,k])for j in Y)),V[k,i],neg(C[i,k])))
    for j,k in product(Y,Z):
        terms.append((U[j,k],B[j,k],neg(add(*(add(C[i,k],W[j,i])for i in X)))))
    for i,j in product(X,Y):
        terms.append((A[i,j],add(*(add(B[j,k],V[k,i])for k in Z)),neg(W[j,i])))
    return [t for t in terms if all(t)]

def check(n,F):
    r=len(F)
    msg=[f'{n} {r}']
    for legs in F:
        for v in legs:
            msg.append(str(len(v))+' '+' '.join(str(i)+' '+str(c)for i,c in sorted(v.items())))
    c=subprocess.run([str(H/'check.run')],input='\n'.join(msg)+'\n',text=True,check=True,capture_output=True)
    d,R,k,U,q,e,ram=map(int,c.stdout.split());assert d==n and R==r and e==0 and k==n**6
    return dict(n=d,rank=r,integer_ordered_coefficients=k,nonzero_updates=U,no_wrap_bound=q,mismatches=e,accumulator_bytes=ram)
def compile(n,p,data):
    A=next(x for x in data if x['file']==p['source'])
    L=parse(A);s=tuple(p['shape']);A0=orient(L,A['format'],s);sh0=[tuple(x)for x in p['inner']]
    for a,G in enumerate(p.get('gauges',[])):A0=simultaneous(A0,a,G)
    Q=[coef(n,tuple(g[j]for g in A0),p['widths'],s0)for j,s0 in enumerate(sh0)]
    R=[];seen=set();log=[]
    for i,j,k in p['paired']:
        pred,o,swap=k
        if swap:i,j=j,i
        best=None
        for f in product((False,True),repeat=3):
            z=pair_terms(sh0[i],sh0[j],Q[i],Q[j],o,f)
            assert len(z)<=pred
            if best is None or len(z)<best[0]:best=len(z),z,f
        r,z,f=best;R+=z;seen.update((i,j));log.append(dict(pair=[i,j],count=r,nominal=pred,tails=f,overlap=o))
    for j,s in enumerate(sh0):
        if j in seen:continue
        L,b=leaf(s,data);F=ordinary(Q[j],L);R.extend(F)
        log.append(dict(leaf=j,shape=s,count=len(F),provenance=b))
    assert len(R)<=p['rank']
    Z=fused([(1,z)for z in R])
    F=[tuple({i:q*v if a==2 else v for i,v in t0}for a,t0 in enumerate(t))for q,t in Z]
    return F,log,len(R)

def main():
    data=load();J=json.loads((H/'ragged-pan-19-21-23-25-27-29-30-31-33-34-35.json').read_text())
    out=[]
    for n in list(map(int,sys.argv[1:]))or [19,21,23,25]:
        p=J['comparison'][str(n)]['plan'];F,log,r=compile(n,p,data)
        Z=check(n,F)
        z=dict(shape=[n]*3,construction=p,exact=Z,method='ragged Pan on ordered bilinear outer lifts; output ordinary row-major',
            factors=[[[[i,c]for i,c in sorted(u.items())]for u in t]for t in F],
            paired_entry_log=log,before_exact_fuse=r,catalogue_source_sha=sh(CAT))
        f=H/f'certificate-ragged-{n}-m{len(F)}.json.gz';f.write_bytes(gzip.compress((json.dumps(z,separators=(',',':'))+'\n').encode(),mtime=0))
        Z.update(file=f.name,sha256=sh(f),prior=J['target'][str(n)],plan=log)
        out.append(Z);print(Z,flush=True)
    f=H/('replay-ragged-'+'-'.join(str(z['n'])for z in out)+'.json');f.write_text(json.dumps(out,indent=2)+'\n');print(f,sh(f))
if __name__=='__main__':main()
