"""Construct actual eight-atom residue representations and test the simplest exact lifts."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import contextlib,io,json,sys,math
from collections import defaultdict,Counter
import numpy as np
from verify_tensor import read
from invariant_gauge import val3,norm
with contextlib.redirect_stdout(io.StringIO()):
 from packet_six_tangent_rank import flatten,echelon,span1,projective
 from packet_12_residue_rank7 import row_support,T as cut,q as reduction
 from packet_six_hensel import coordinates as cin
sys.path.insert(0,str(Path('../astra-A').resolve()))
from fmm_a26_integral_smith_basis import smith
F=Path('FMM-D13-313-35-dirty-scheme.json');dims,T,_,_,h=read(F)
T=[norm(f,w) for w,*f in T]
Q0=json.load(open('packet_18_residue_result.json'))['rows'][1]['ids']
ids=[j for j in Q0 if val3(T[j][0])<0]
N=[dims[k]*dims[(k+1)%3] for k in range(3)]
R=[];U=[]
for ax,n in enumerate(N):
    V=[dict(T[j][1][ax]) for j in ids]
    s,B,C=smith([[v.get(i,0) for v in V] for i in range(n)])
    R.append([[s[i]*c[j] for i,c in enumerate(C)] for j in range(len(V))]);U.append(B)
d=[len(r[0]) for r in R];ones={}
Z=np.zeros(d,dtype=np.int64)
for z in product(*(range(k) for k in d)):
    v=sum(3*T[j][0]*R[0][i][z[0]]*R[1][i][z[1]]*R[2][i][z[2]] for i,j in enumerate(ids))
    assert v.denominator==1
    Z[z]=int(v);ones[z]=int(v)%3
F0=[flatten(ones,ax,d) for ax in range(3)]
V=echelon(F0[1]);r=len(V)
C0=row_support(V,d[2],d[0])
U0=tuple(tuple(r[i*d[0]+j] for j,i in product(range(d[0]),range(d[2]))) for r in V)
A0=row_support(U0,d[0],d[2])
def reconstruct(j,a):
    # Derive the hidden-coordinate lift of the saturated residue support.
    F=F0[j];V=[F[i] for i in a]
    K=[cin(f,V) for f in F]
    return np.array(K,dtype=np.int64)
iA=reconstruct(0,A0);iC=reconstruct(2,C0)
E=echelon([cut(v,d[2],d[0],C0,A0) for v in V]);assert len(E)==7
F2=[cut(v,d[2],d[0],C0,A0) for v in F0[1]]
piv={next(i for i,v in enumerate(e) if v):e for e in E}
G=defaultdict(list);K=[]
for a,b in product(projective(len(C0)),projective(len(A0))):
    x=tuple(v*w%3 for v,w in product(a,b));hh=reduction(x,piv)
    if any(hh):
        c=next(z for z in hh if z)
        G[tuple(z*c%3 for z in hh)].append((x,a,b))
    else:K.append((x,a,b))
def rankp(A):
    B=np.copy(A)%65521
    k=0
    for i in range(B.shape[1]):
        j=np.flatnonzero(B[k:,i]);p=65521
        if not len(j):continue
        j0=k+int(j[0]);B[[k,j0]]=B[[j0,k]];a=pow(int(B[k,i]),-1,p)
        B[k+1:,i:]=(B[k+1:,i:]-(B[k+1:,i]*a%p)[:,None]*B[k,i:][None,:])%p
        k+=1
    return k
def rep(r):
    r=np.asarray(r,dtype=np.int64)%3
    return np.where(r==2,-1,r)
def build(samples):
    YY=[x for x,c,a in samples]
    c=[cin(v,YY) for v in F2]
    items=[]
    for j,(xx,u,v) in enumerate(samples):
        A=rep(iA@np.array(v));C=rep(iC@np.array(u))
        B=rep([q[j] for q in c])
        items.append((A,B,C))
    L=Z-sum(np.einsum('i,j,k->ijk',*x) for x in items)
    assert np.all(L%3==0)
    L//=3
    return [rankp(np.moveaxis(L,k,0).reshape(d[k],-1)) for k in range(3)],items,L
out=[];mcount=0
for k,z in G.items():
    X=K+z
    if len(echelon([p[0] for p in X]))!=8:continue
    for samples in combinations(X,8):
        if len(echelon([r[0] for r in samples]))!=8:continue
        v,ts,L=build(samples);mcount+=1
        ent=dict(rank=v,first_keys=k,atoms=[[list(map(int,t)) for t in s] for s in ts],clean_entries=int(np.count_nonzero(L)))
        if not out or (max(v),sum(v))<min((max(q['rank']),sum(q['rank'])) for q in out):print('improved',v,'nnz',ent['clean_entries'],flush=True)
        out.append(ent)
        if mcount>=1000:break
    if mcount>=1000:break
out.sort(key=lambda q:(max(q['rank']),sum(q['rank']),q['clean_entries']))
Path('packet_18_construct_residue_result.json').write_text(json.dumps(dict(sha=h,dirty_ids=ids,dims=d,attempts=mcount,
    best=out[:6],hist=dict((str(k),v)for k,v in Counter(tuple(q['rank']) for q in out).items())),indent=2)+'\n')
print(d,'attempts',mcount,'best',[r['rank'] for r in out[:3]],flush=True)
