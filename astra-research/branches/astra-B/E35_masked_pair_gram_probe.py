"""Exact pair-kernel scout from a full prime-field Hadamard Gram matrix."""
from pathlib import Path
from itertools import product
import sys,json,time,gzip,hashlib,subprocess
from fractions import Fraction as F
import numpy as np
from flint import nmod_mat
from install_E51_column_aggregate import load,read,normalize,write
from scout_projected_noncommon_pair_kernels import modular,lift,pair
from E35_three_defect_triple_star_masks import archival

P=65521

def gram(U,S,k,prime=P):
    n=len(U);nn=[S[i]*S[(i+1)%3]for i in range(3)];A=[]
    for i in ((k+1)%3,(k+2)%3):
        H=np.zeros((n,nn[i]),np.float64)
        for r,(w,V)in enumerate(U):
            for j,c in V[i]:
                x=c%prime;H[r,j]=x-prime if x>prime//2 else x
        assert nn[i]*(prime//2)**2<2**53
        R=H@H.T;assert np.isfinite(R).all()and np.equal(R,np.rint(R)).all();A.append(R.astype(np.int64)%prime)
    Q=(A[0]*A[1])%prime;assert np.array_equal(Q,Q.T)
    return nmod_mat(n,n,Q.ravel().tolist(),prime)


def apply(U,k,rel):
    keep=set(range(len(U)));A=list(U);V={}
    for i,W in rel:
        wi,Gi=A[i];keep.remove(i)
        assert all(j in keep for j,c in W)
        for j,c in W:
            wj,Gj=A[j];R=V.setdefault(j,{a:wj*y for a,y in Gj[k]})
            for a,x in Gi[k]:R[a]=R.get(a,0)+wi*c*x
    for j,T in V.items():
        w,H=normalize(T)
        if not w:keep.remove(j);continue
        x=list(A[j][1]);x[k]=tuple(H);A[j]=(w,tuple(x))
    return [t for j,t in enumerate(A)if j in keep]


def phase(U,S,k):
    t0=time.monotonic();n=len(U);M=gram(U,S,k);N,z=M.nullspace();print('Gram',k,n-z,z,time.monotonic()-t0,flush=True)
    if not z:return [],dict(phase=k,rank=n,kernel_modp=0,supports=[],verified_relations=0,seconds=time.monotonic()-t0)
    spans=[tuple(j for j in range(n)if N[j,i])for i in range(z)];row_use=[0]*n
    for rr in spans:
        for j in rr:row_use[j]+=1
    order=sorted(range(z),key=lambda j:len(spans[j]));piv=[];recovered=[];X={};
    for i in order:
        r0=spans[i]
        if len(r0)>160:break
        if set(r0)&set(piv):continue
        options=[q for q in r0 if row_use[q]==1]
        target=max(options)if options else r0[-1];rr=tuple(q for q in r0 if q!=target)+(target,)
        for j in rr:
            if j not in X:X[j]=pair(U[j][1],k)
        L=[X[j]for j in rr];B,h,C=modular(L)
        last=len(rr)-1
        if last in C:
            l=lift(L,B,h,last)
            if l is not None:piv.append(rr[last]);recovered.append((rr[last],[(rr[j],a)for j,a in l]))
    assert all(not set(piv)&{j for j,a in t}for i,t in recovered)
    return recovered,dict(phase=k,rank=n,kernel_modp=z,supports=sorted(map(len,spans)),verified_relations=len(recovered),seconds=time.monotonic()-t0)


def run(cert):
    p=Path(cert);J=json.loads(p.read_bytes());src=Path(J['physical']['archive']);masks=[J[k+'_holes']for k in 'ABC'];t0=time.monotonic()
    with gzip.open(src,'rt')as f:S,r=load(f);U=list(map(read,f));assert r==len(U)
    history=[];rel0={};before=len(U)
    for k in range(3):
        rel,D=phase(U,S,k);history.append(D)
        if rel:rel0[k]=[(i,[(j,str(x))for j,x in q])for i,q in rel];U=apply(U,k,rel)
    O=dict(shape=S,archive=src.name,input_rank=before,rank=len(U),phases=history,relations=rel0,scope='same masks, full Gram over F65521 with exact integer dot-product bounds; positive relations proven coefficient-for-coefficient over Q, absence only if full Gram rank',seconds=time.monotonic()-t0)
    if len(U)<before:
        name='x'.join(map(str,S))+f'_m{len(U)}_Q_B-'+('EVEN-STAR' if len(set(S))==1 else 'ODD-POTENTIAL-STAR')+f'-EXACT-PAIR-from{before}'
        if len(set(S))==1: O['physical']=archival(S[0],U,name,masks)
        else:
            from E35_odd_triangle_star_potential_materialize import verify
            O['physical']=verify(S,U,name,masks)
        O.update({k:J[k]for k in ('A_holes','B_holes','C_holes')});Path(name+'-certificate.json').write_text(json.dumps(O,indent=2)+'\n')
    p.with_name(p.name.removesuffix('-certificate.json')+'-pair-gram-160.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k!='relations'},flush=True)
if __name__=='__main__':run(sys.argv[1])
