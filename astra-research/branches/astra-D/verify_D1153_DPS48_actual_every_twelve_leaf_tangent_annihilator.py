#!/usr/bin/env python3
"""All four twelve-leaf code collisions versus actual integral Strassen Jacobian."""
from pathlib import Path
src=Path('verify_D1148_DPS48_actual_twelve_leaf_tangent_annihilator.py').read_text()
exec(src[:src.index('q=Path(')])
P=65521;z=next(x for x in range(P)if (x*x-x+1)%P==0)
ev=lambda x:(int(x[0])+z*int(x[1]))%P
F=np.array([[[[ev(z)for z in ray]for ray in Q]for Q in R]for R in V],np.int64)
src=Path('verify-D1046-DPS48-all-ring-336-Eisenstein.json')
D=json.loads(src.read_text());assert D['denominator']==1
U=np.array(D['term_factors'],np.int64).reshape(48,7,3,4,2,4,2).transpose(0,1,2,3,5,4,6).reshape(48,7,3,16,2,2)%P
Cs=np.zeros((48,7,3,4),np.int64)
K0=range(32,48)
for a in range(3):
    l,r=(list(map(list,zip(*S))),list(map(list,zip(*A)))) if a<2 else (A,S)
    L=np.array([[ev(v)for v in row]for row in l],np.int64)
    R=np.array([[ev(v)for v in row]for row in r],np.int64)
    Y=((L@U[:,:,a]@R)%P).reshape(48,7,16,4).transpose(0,1,3,2)
    for h in K0:
      for s in range(4):
        ray=F[a,h,s]
        j=next(j for j,v in enumerate(ray)if v)
        M=Y[h,:,s,j]*pow(int(ray[j]),-1,P)%P
        assert np.array_equal((M[:,None]*ray[None,:])%P,Y[h,:,s])
        Cs[h,:,a,s]=M
def circ(W,se):
    J=[]
    loc=[]
    for h in W:
      Y=[F[a,h,se[a]]for a in range(3)]
      p=[next(i for i,v in enumerate(y)if v)for y in Y]
      for a,j in product(range(3),range(16)):
        if a and j==p[a]:continue
        L0=[Y[b]for b in range(3)if b!=a]
        R=np.zeros((16,16,16),np.int64)
        q0=[slice(None)]*3;q0[a]=j;R[tuple(q0)]=np.outer(*L0)
        J.append(R.reshape(-1)%P)
        loc.append((h,a,j))
    R=np.array(J)
    N,n=mod(R.T,P).nullspace()
    assert n==1
    co=np.zeros((12,3,16),np.int64)
    for j,(h,a,k)in enumerate(loc):co[W.index(h),a,k]=int(N[j,0])
    assert not np.any(np.array([int(N[j,0])for j in range(len(R))])@R%P)
    return co
by={}
P0=[]
pin=Path('D1149-all-twelve-supports.log')
for l in pin.read_text().splitlines():
 v=l.split()
 if v[0]=='mask':P0.append(int(v[1]));assert v[-1]=='1'
 else:
    t=int(v[0])
    for m in set(P0):by.setdefault(m,[]).append((t//16,t//4%4,t%4))
    P0=[]
assert len(by)==4 and all(len(v)==16 for v in by.values())
Y0=[]
for m,se in sorted(by.items()):
 W=[i for i in K0 if m>>i&1];assert len(W)==12
 co=np.stack([circ(W,s)for s in se])
 M=[];rv=[]
 for k,h in enumerate(W):
    for a in range(3):
        ii=[b for b in range(3)if b!=a]
        H=np.einsum('ti,tj->tij',Cs[h,:,ii[0]],Cs[h,:,ii[1]])%P
        C,n=mod(H.reshape(7,16),P).nullspace()
        assert n==9,(k,a)
        C=np.array([[int(C[i,j])for i in range(16)]for j in range(9)],np.int64)
        for t in range(4):
            u=F[a,h,t];j=next(j for j,v in enumerate(u)if v)
            W0=np.eye(16,dtype=np.int64)
            W0[:,j]-=u*pow(int(u[j]),-1,P)%P
            assert not np.any(W0@u%P)
            L=np.zeros((16,16,9),np.int64)
            for i,s in enumerate(se):
                if s[a]!=t:continue
                q=4*s[ii[0]]+s[ii[1]]
                L[i]=((W0@co[i,k,a])%P)[:,None]*C[:,q][None,:]%P
            M.append(L.reshape(16,-1).T)
            rv.extend([(h,a,t,k0,k1)for k0 in range(16)for k1 in range(9)])
 R=np.concatenate(M)
 F0,r=mod(R,P).rref();assert r==16
 F1,rr=mod(R.T,P).rref();assert rr==r
 rs=[next(i for i in range(len(R))if F1[j,i])for j in range(r)]
 p=int(mod(R[rs],P).det());assert p
 print(W,'rank',r,'minor',p,flush=True)
 Y0.append(dict(W=W,sectors=se,rows=len(R),cols=16,rank=r,selected_minor=([rv[j]for j in rs],p)))
O0=dict(mode='actual standard integral strain in D1046',independent_exact_sources=[sha256(p0.read_bytes()).hexdigest()for p0 in (pin,src)],
 prime=P,z=z,cases=Y0)
s=json.dumps(O0,indent=2)+'\n';Path('verify-D1153-DPS48-actual-every-12-leaf-tangent-annihilator.json').write_text(s)
print(sha256(s.encode()).hexdigest())
