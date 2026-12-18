"""Measure true differential deformation directions after elementary flip tangents."""
from collections import defaultdict, Counter
from itertools import product,combinations
from pathlib import Path
from fractions import Fraction as Q
import json
import numpy as np
from flint import nmod_mat

from hashlib import sha256
from invariant_gauge import norm
F=Path('../astra-F/rank48-public/4x4x4_48_201_residual_rank17_binary_verified_flip_gauge0_integral.json')
raw=json.loads(F.read_text())['factors']
T=[]
for V in raw:
    w,G=norm([[(i,int(x)) for i,x in enumerate(f) if x] for f in V],Q(1))
    T.append((w,*[tuple(dict(s).get(i,0) for i in range(8)) for s in G]))
ids=list(range(len(T)))
sha=sha256(F.read_bytes()).hexdigest()

mod=65521

def f(a):
    t=Q(a)
    return t.numerator*pow(t.denominator,-1,mod)%mod

def ff(M):return nmod_mat(len(M),len(M[0]),np.asarray(M,dtype=np.int64).ravel().tolist(),mod)

def main():
    sh=tuple(len(a) for a in T[0][1:]);layout=[];atom=[]
    for j,(w,*Fs) in enumerate(T):
        piv=[next(i for i,x in enumerate(z) if x) for z in Fs[:2]]
        c=[np.array(z,dtype=np.int64)%mod for z in Fs]
        c[2]=c[2]*f(w)%mod
        atom.append((piv,c))
        for k,r in enumerate(c):
            for i in range(len(r)):
                if k<2 and piv[k]==i:continue
                layout.append((j,k,i))
    cols=[]
    for j,k,i in layout:
        p,c=atom[j]
        z=[r.copy() for r in c]
        z[k]=np.zeros(len(z[k]),dtype=np.int64);z[k][i]=1
        cols.append(np.einsum('i,j,k->ijk',*z).ravel()%mod)
    J=np.asarray(cols,dtype=np.int64).T
    r=ff(J).rank()
    ix={a:k for k,a in enumerate(layout)}
    moves=[]
    desc=[]
    for i,j in combinations(range(len(T)),2):
        wi,*U=T[i];wj,*V=T[j]
        for k in range(3):
            if U[k]!=V[k]:continue
            for i0,j0 in ((i,j),(j,i)):
                w0,*X=T[i0];w1,*Y=T[j0]
                a,b=(k+1)%3,(k+2)%3
                p=np.zeros(len(layout),dtype=np.int64)
                for idx,ax,delta in ((i0,a,Y[a]),(j0,b,[-w0/w1*x for x in X[b]])):
                    piv,F=atom[idx];dz=np.array([f(x) for x in delta])
                    if ax==2:dz=dz*f(T[idx][0])%mod
                    if ax<2:
                        s=dz[piv[ax]]*pow(int(F[ax][piv[ax]]),-1,mod)%mod
                        dz=(dz-s*F[ax])%mod
                        p[[ix[idx,2,v] for v in range(len(F[2]))]]+=F[2]*s%mod
                    for i0x,aa in enumerate(dz):
                        if (idx,ax,i0x) in ix:p[ix[idx,ax,i0x]]+=aa
                p%=mod;assert not (J@p%mod).any(),(i,j,k)
                moves.append(p);desc.append((i0,j0,k))
    rank=ff(moves).rank() if moves else 0
    q=dict(dims=sh,ids=ids,source_sha=sha,jacobian_vars=len(layout),jacobian_rank=r,nullity=len(layout)-r,
         exact_pair_flip_tangents=len(moves),rank_of_flip_tangents_mod_prime=rank,additional_tangent_upper=len(layout)-r-rank)
    if len(layout)-r>rank:
        # Nonzero vectors here are directions for further exact Q work, not
        # exact liftability by themselves.
        C,n=ff(J).nullspace()
        Z=np.array([[int(C[i,j]) for i in range(C.nrows())] for j in range(n)],dtype=np.int64)
        N=list(moves);R=rank;new=[]
        for p in Z:
            s=ff([*N,p]).rank()
            if s<=R:continue
            new.append([(layout[i],int(v)) for i,v in enumerate(p) if v]);N.append(p);R=s
        q['extra_tangent_witnesses_mod_prime']=new
    Path('audit_F_DPS201_rank17_tangent_result.json').write_text(json.dumps(q,indent=2)+'\n')
    print({k:v for k,v in q.items() if k!='extra_tangent_witnesses_mod_prime'},flush=True)
if __name__=='__main__':main()
