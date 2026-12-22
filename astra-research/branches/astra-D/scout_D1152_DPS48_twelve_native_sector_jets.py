#!/usr/bin/env python3
"""Normalized 12-leaf pure-spectral formal chart at actual native amplitudes."""
from pathlib import Path
src=Path('verify_D1148_DPS48_actual_twelve_leaf_tangent_annihilator.py').read_text()
exec(src[:src.index('co=np.zeros')])
import sys
nmax=int(sys.argv[1])if len(sys.argv)>1 else 12
which=int(sys.argv[2])if len(sys.argv)>2 else 0
out=[]
def ten(U,V,W):return np.einsum('ti,tj,tk->ijk',U,V,W).reshape(-1)%P
for chart in O:
    t=chart['i'];se=(t//16,t//4%4,t%4)
    if se[0]%2!=se[1]//2 or (which>=0 and t!=which):continue
    Dd=np.einsum('ht,ht,ht->h',*(Cs[W,:,a,se[a]]for a in range(3)))%P
    assert np.all(Dd)
    H=np.stack([F[a,W,se[a]]for a in range(3)],axis=1)
    H[:,2,:]=H[:,2,:]*Dd[:,None]%P
    L=[];loc=[]
    for h in range(12):
      Y=H[h]
      for a,j in product(range(3),range(16)):
        if a and j==next(k for k,i in enumerate(Y[a])if i):continue
        L0=[Y[b]for b in range(3)if b!=a]
        R=np.zeros((16,16,16),np.int64)
        q0=[slice(None)]*3;q0[a]=j;R[tuple(q0)]=np.outer(*L0)
        L.append(R.reshape(-1)%P)
        loc.append((h,a,j))
    R=np.array(L)
    V0,d=mod(R.T,P).rref();assert d==551
    cs=[next(i for i in range(552)if V0[j,i])for j in range(d)]
    ran=set(cs);j=next(i for i in range(552)if i not in ran);cc=loc[j]
    V0,d0=mod(R[cs],P).rref();assert d0==d
    rs=[next(i for i in range(4096)if V0[j,i])for j in range(d)]
    T=mod(R[np.ix_(cs,rs)].T,P).inv()
    M=np.array([[int(T[i,j])for j in range(d)]for i in range(d)],np.int64)
    sols=[H]
    # The free coordinate is exactly the expansion parameter.
    NN=[]
    for n in range(1,nmax+1):
        err=np.zeros(4096,np.int64)
        for i in range(n):
          for j0 in range(n-i+1):
            k=n-i-j0
            if max(i,j0,k)>=n:continue
            err+=ten(sols[i][:,0,:],sols[j0][:,1,:],sols[k][:,2,:])
        err%=P
        if n==1:err=(err+R[j])%P
        c=-(M@err[rs])%P
        z1=(err+c@R[cs])%P
        if any(z1):
          ij=int(np.flatnonzero(z1)[0])
          print('sector',t,'OBSTRUCTION order',n,'at',ij,'residue',z1[ij],flush=True)
          NN.append((n,ij,int(z1[ij])));break
        A=np.zeros_like(H)
        for (h,a,j0),v in zip([loc[k]for k in cs],c):A[h,a,j0]=v
        if n==1:A[cc]=1
        sols.append(A)
        print('sector',t,'order',n,'solved',flush=True)
    s=json.dumps(dict(sector=t,free_idx=cc,rank=d,rows_checked=4096,field=P,root=z,obstruction=NN,
                      jet_coefficients=[x.tolist()for x in sols]),separators=(',',':'))+'\n'
    f=Path(f'scout-D1152-DPS48-twelve-native-sector-{t:02}-jets.json');f.write_text(s)
    print(f,sha256(s.encode()).hexdigest())
