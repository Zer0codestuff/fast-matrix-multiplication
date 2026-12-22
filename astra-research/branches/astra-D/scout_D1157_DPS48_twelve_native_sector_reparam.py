#!/usr/bin/env python3
"""Rational reparameterization of the twelve-product pure matched chart, modular scout."""
from pathlib import Path
import numpy as np, json, sys
from sympy import isprime
from hashlib import sha256
from verify_D873_DPS48_full_tangent import mod
P=int(sys.argv[1])if len(sys.argv)>1 else 65521
assert P<=500000 and P%6==1 and isprime(P)
zz=[x for x in range(P)if (x*x-x+1)%P==0];assert len(zz)==2
idx=int(sys.argv[2])if len(sys.argv)>2 else 0
z=zz[idx]
src=Path('verify_D1148_DPS48_actual_twelve_leaf_tangent_annihilator.py').read_text()
exec(src[:src.index('co=np.zeros')].replace('P=65521;z=next(x for x in range(P)if (x*x-x+1)%P==0)','assert P and z'))
prefix=Path('scout_D1152_DPS48_twelve_native_sector_jets.py').read_text()
q=prefix.index('nmax=')
prefix=prefix[q:prefix.index('    s=json.dumps(dict(sector=t')]
prefix=prefix.replace("nmax=int(sys.argv[1])if len(sys.argv)>1 else 12","nmax=16").replace("which=int(sys.argv[2])if len(sys.argv)>2 else 0","which=0").replace("print('sector',t,'order',n,'solved',flush=True)","pass")
exec(prefix)
assert len(sols)==17 and not NN
S1=np.stack(sols).reshape(len(sols),576)
N=len(S1);j0=(5*3+1)*16+2
u=S1[:,j0].copy();u[0]=0
assert u[1]
def powers(t):
 B=[np.zeros(N,np.int64)];B[0][0]=1
 for n in range(1,N):B.append(np.convolve(B[-1],t)[:N]%P)
 return np.stack(B)
T=np.zeros(N,np.int64);T[1]=pow(int(u[1]),-1,P)
for n in range(2,N):
  T[n]=-int((u@powers(T)%P)[n])*pow(int(u[1]),-1,P)%P
K=powers(T)
assert np.array_equal(u@K%P,np.eye(N,dtype=np.int64)[1])
Sp=K.T@S1%P
assert np.array_equal((Sp[:,j0]-Sp[0,j0]*np.eye(N,dtype=np.int64)[0])%P,np.eye(N,dtype=np.int64)[1])
def rational(s,n,d):
    M=[];B=[]
    for j in range(n+1,len(s)):
       M.append(np.array([s[j-i]if j>=i else np.zeros(s.shape[1],np.int64)for i in range(1,d+1)]).T)
       B.append(-s[j])
    T=np.concatenate(M)
    A=np.concatenate(B)%P
    if not d:return [] if not np.any(A) else None
    F,r=mod(np.column_stack([T,A])%P,P).rref()
    i=[next(j for j in range(d+1) if F[k,j])for k in range(r)]
    if d in i:return None
    Q=np.array([0]*d)
    for k,j in enumerate(i):Q[j]=int(F[k,d])
    assert np.array_equal(T@Q%P,A)
    return Q.tolist()
def model(H):
 for dAll in range(13):
  for n in range(dAll+1):
    d=dAll-n
    q=rational(H,n,d)
    if q is None:continue
    q=[1]+q;N0=[]
    for j in range(n+1):N0.append(sum(q[i]*H[j-i]for i in range(min(j,d)+1))%P)
    return q,np.stack(N0).tolist()
 return None
A=[]
for h,a in product(range(12),range(3)):
 j=(h*3+a)*16
 C=model(Sp[:,j:j+16])
 assert C is not None,(h,a)
 D,U=C
 print(h,a,len(U)-1,len(D)-1,D,flush=True)
 A.append(C)
B={'p':P,'z':z,'free_old':cc,'new_param_coordinate':j0,'t_of_y':model(T[:,None]),'factors':A}
txt=json.dumps(B,separators=(',',':'))+'\n';p=Path(f'scout-D1157-DPS48-twelve-native-sector-{P}-{idx}-reparam.json');p.write_text(txt)
print(p,sha256(txt.encode()).hexdigest())
