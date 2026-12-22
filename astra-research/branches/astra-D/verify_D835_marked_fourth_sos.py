#!/usr/bin/env python3
"""D835 certified marked-output quartic rebalance and fixed-entry transition bracket."""
from verify_D827_DPS48_exact_fourth_twirl import set_up, transposition, apply, perms, D, P, M, load, np, sms, Path, json, product
from fractions import Fraction

def raw_gram():
 H,K,J=set_up();T=load();I=list(range(4));
 U,B,W=[np.array([v[i] for v in T],object) for i in range(3)]
 for Z in [U,4*B,4*W]:assert all(x.denominator==1 for x in Z.flat)
 U=np.asarray(U,np.int64);B=np.asarray(4*B,np.int64)
 # load() stores the cyclic CA leg; reconstruct in physical output A-row/B-col order.
 W=np.asarray(4*W[:,[4*q+p for p,q in product(range(4),repeat=2)]],np.int64)
 assert (W==np.array(sms(Path("d801-dps-public-4x4x4-accurate_P.sms")),float).T*4).all()
 U=U[:,P[:,0]]*U[:,P[:,1]];B=B[:,P[:,0]]*B[:,P[:,1]]
 A=[np.zeros((len(h),len(h)),np.int64)for h in H]
 for p,q in product(range(4),repeat=2):
  F=perms(transposition(0,p),I,transposition(0,q))
  w=W[:,4*p+q]**4
  for a,h in zip(A,H):
   b=F[h]; X=U[:,b//M]*B[:,b%M]
   a+=X.T@(w[:,None]*X)
 assert max(np.max(abs(a)) for a in A)<(1<<32)
 den=16*4**8
 # Reynolds over the physical output stabilizer: factor Sn into right (or left) transposition cosets.
 for axis,begin in [(0,1),(1,0),(2,1)]:
  for end in range(begin+1,4):
   R=[a.copy() for a in A]
   for pos in range(begin,end):
    z=[I,I,I];z[axis]=transposition(pos,end)
    for a,b in zip(R,apply(A,H,K,J,perms(*z))):a+=b
   A=R;den*=end-begin+1
 assert den==16*864*4**8
 mult=np.array([1+(a!=b)for a,b in D],np.int64)
 mult=(mult[:,None]*mult[None,:]).reshape(-1)
 return H,A,den,mult

def main():
 H,raw,den,mult=raw_gram();assert den==27*2**25
 K=np.zeros(M*M,dtype=np.int64);J=K.copy()
 for i,h in enumerate(H):K[h]=i;J[h]=np.arange(len(h))
 DG={p:i for i,p in enumerate(D)};A1=np.zeros((M,M),dtype=np.int64);A2=A1.copy()
 for i,(a,b)in enumerate(D):
  for j,(c,d)in enumerate(D):
   if a==b and c==d:A1[i,j]=A2[i,j]=DG[tuple(sorted((a,c)))]
   else:A1[i,j]=i;A2[i,j]=j
 B0=[np.zeros_like(X)for X in raw]
 # Move both legs' paired distinct pure squares to diagonal factors. Same monomial.
 for h,X in zip(H,raw):
  a,b=h//M,h%M
  i=A1[a[:,None],a[None,:]]*M+A1[b[:,None],b[None,:]]
  j=A2[a[:,None],a[None,:]]*M+A2[b[:,None],b[None,:]]
  assert (K[i]==K[j]).all()
  w=(16*mult[h][:,None]*mult[h][None,:])//(mult[i]*mult[j])
  assert (w*(mult[i]*mult[j])==16*mult[h][:,None]*mult[h][None,:]).all()
  z=K[i];ki=J[i];kj=J[j];v=w*X
  for m in set(z.flatten()):
   ok=z==m;np.add.at(B0[m],(ki[ok],kj[ok]),v[ok])
 den*=16;assert den==27*2**29;L2=2**52;L=2**26;MARG=[]
 for G,h in zip(B0,H):
  assert np.max(abs(G))<=den and (G==G.T).all()
  tar=-G*2**23;tar[np.diag_indices(len(h))]+=((27*3*2**48)//mult[h])
  lt=np.linalg.cholesky(tar.astype(float)/L2 - np.eye(len(h))*0.0001)
  assert np.max(abs(lt))<8
  l=np.rint(lt*L).astype(np.int64)
  assert all(sum(int(z)**2 for z in row)<32*L2 for row in l)
  r=tar-l@l.T
  assert (r==r.T).all() and np.max(abs(r))<L2//1024
  dd=(2*np.diag(r)-abs(r).sum(axis=1));assert dd.min()>0
  MARG.append(int(dd.min()))
 # Entry threshold upper via the D832 exact multiplier histogram at p=495/64.
 cert=json.loads(Path('verify-D832-eighth-moment-branching.json').read_text());counts=cert['histogram_of_scaled_absolute_child_multiplier'];N=cert['orientations']
 power=495;root=128;unit=2**20
 def floor_mon(j):
  if j==0:return 0
  num=unit**root*j**(2*power);den=(16**2*8)**power
  lo,hi=0,unit
  while hi**root*den<=num:hi*=2
  while lo+1<hi:
   m=(hi+lo)//2
   if m**root*den<=num:lo=m
   else:hi=m
  assert lo**root*den<=num<hi**root*den
  return lo
 above=Fraction(sum(c*floor_mon(int(j))for j,c in counts.items()),N*unit)
 assert above>1
 assert (Fraction(3,16)**64*2**153)<1
 o=dict(spectral_marked_quartic_cap='3/16',strict_blocks=len(MARG),min_integer_marg=min(MARG),entry_root_lower='179/32',entry_root_upper='495/64',witness_lower_at_495_over_64=str(above))
 Path('verify-D835-marked-fourth-sos.json').write_text(json.dumps(o,indent=2)+'\n');print(json.dumps(o),flush=True)
if __name__=='__main__':main()
