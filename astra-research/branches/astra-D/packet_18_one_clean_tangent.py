"""One-clean-term tangent filters for concrete eight-atom residue completions."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import contextlib,io,json,sys
import numpy as np
from verify_tensor import read
from invariant_gauge import val3,norm
with contextlib.redirect_stdout(io.StringIO()):
 from packet_six_tangent_rank import flatten,echelon,projective
 from packet_six_hensel import coordinates as cin
sys.path.insert(0,str(Path('../astra-A').resolve()))
from fmm_a26_integral_smith_basis import smith
F=Path('FMM-D13-313-35-dirty-scheme.json');dims,T,_,_,h=read(F)
T=[norm(f,w) for w,*f in T]
Q0=json.load(open('packet_18_construct_residue_result.json'))
ids=Q0['dirty_ids'];N=[dims[k]*dims[(k+1)%3] for k in range(3)]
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
PW=[];ds=[]
for j in range(3):
    F=F0[j];rows=[]
    for i,v in enumerate(F):
        if len(echelon([F[k] for k in rows]+[v]))>len(rows):rows.append(i)
    M=[cin(f,[F[i] for i in rows]) for f in F]
    E=[list(map(int,np.eye(d[j],dtype=np.int64)[i])) for i in rows]
    for i in range(d[j]):
        if i in rows:continue
        u=[0]*d[j];u[i]=1
        for k,q in zip(rows,M[i]):u[k]=-q if q<2 else 1
        E.append(u)
    PW.append(np.asarray(E,dtype=np.int64));ds.append(len(rows))
ZZ=np.einsum('ai,bj,ck,ijk->abc',*PW,Z)
def quotient(v,R):
    z=list(v)
    for k,r in R.items():
        w=z[k]
        if w:z=[(a-w*b)%3 for a,b in zip(z,r)]
    return z
def basis(V):
    R=echelon(V)
    return {next(i for i,v in enumerate(r) if v):r for r in R}
def supp(T,axes):
    return [int(np.any(T)) for t0 in []]
def sector(T,ext):
    idx=tuple(slice(ds[i],None) if i in ext else slice(0,ds[i]) for i in range(3))
    return T[idx]
def tan(T):
    a,b,c=T
    return [np.einsum('i,j,k->ijk',x,b,c).ravel() for x in np.eye(len(a),dtype=np.int64)]+[
           np.einsum('i,j,k->ijk',a,x,c).ravel() for x in np.eye(len(b),dtype=np.int64)]+[
           np.einsum('i,j,k->ijk',a,b,x).ravel() for x in np.eye(len(c),dtype=np.int64)]
def inner_solve(H,V):
    Q=basis([v for t in V for v in tan(t)])
    L=quotient(H.ravel(),Q)
    if not any(L):return 'zero',len(Q)
    idx=[i for i in range(H.size) if i not in Q];L=[L[k] for k in idx]
    for a,c in product(projective(ds[0]),projective(ds[2])):
        G=[quotient(np.einsum('i,j,k->ijk',a,b,c).ravel(),Q) for b in np.eye(ds[1],dtype=np.int64)]
        P=basis([[x[k] for k in idx] for x in G])
        if not any(quotient(L,P)):return (a,c),len(Q)
    return None,len(Q)
out=[]
for it,Y in enumerate(Q0['best']):
    W=[];Y0=[]
    for s in Y['atoms']:
        aa=[PW[i]@np.asarray(v,dtype=np.int64)%3 for i,v in enumerate(s)]
        assert all(not np.any(v[ds[i]:]) for i,v in enumerate(aa))
        W.append(tuple(v[:ds[i]] for i,v in enumerate(aa)))
        Y0.append([np.where(a==2,-1,a) for a in aa])
    H=ZZ-sum(np.einsum('i,j,k->ijk',*x) for x in Y0)
    assert np.all(H%3==0)
    H=H//3%3
    r=[]
    for k in range(3):
        q,p=(k+1)%3,(k+2)%3
        pair_basis=basis([np.einsum('i,j->ij',x[q],x[p]).ravel() for x in W])
        f0=np.moveaxis(sector(H,{k}),k,0)
        if (k,q,p)!=(k,*sorted((q,p))):f0=f0.transpose(0,2,1)
        res=[quotient(c.ravel(),pair_basis) for c in f0]
        r.append(len(echelon(res)))
    entry=dict(case=it,rank_one_external_sector_after_pairspan=r)
    if not any(r):
        yes,n=inner_solve(sector(H,set()),W);entry['interior_clean_factor_ac']=yes;entry['interior_tangent_rank']=n
    out.append(entry)
    print(entry,flush=True)
Path('packet_18_one_clean_tangent_result.json').write_text(json.dumps(dict(sha=h,ids=ids,rows=out),indent=2)+'\n')
