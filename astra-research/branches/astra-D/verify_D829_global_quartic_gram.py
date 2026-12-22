#!/usr/bin/env python3
"""Exact PSD certificate of a gauge-averaged global output quartic via SOS reallocation."""
from verify_D827_DPS48_exact_fourth_twirl import set_up, transposition, apply, perms, D, P, M, load, np, sms, Path, json

LAMBDA=[48,67918684,26,52902891,17747,968950,2639,48,4235,3708234510,5827,16]
KEYS=[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1),(1,2,0),(1,2,1)]
def raw_gram():
 H,K,J=set_up();T=load();I=list(range(4));
 U,B,W=[np.array([v[i] for v in T],object) for i in range(3)]
 for Z in [U,4*B,4*W]:assert all(x.denominator==1 for x in Z.flat)
 U=np.asarray(U,np.int64);B=np.asarray(4*B,np.int64);W=np.asarray(4*W,np.int64)
 assert all(np.max(abs(v))<=z for v,z in zip([U,B,W],[2,4,4]))
 U=U[:,P[:,0]]*U[:,P[:,1]];B=B[:,P[:,0]]*B[:,P[:,1]]
 # W enters summed over all positions, so physical/trace order has no effect here.
 w=np.sum(W**4,axis=1);O=[]
 for h in H:
  b=U[:,h//M]*B[:,h%M];O.append(b.T@(w[:,None]*b))
 den=4**8
 for axis in range(3):
  for end in range(1,4):
   R=[a.copy() for a in O]
   for pos in range(end):
    z=[I,I,I];z[axis]=transposition(pos,end)
    for a,b in zip(R,apply(O,H,K,J,perms(*z))):a+=b
   O=R;den*=end+1
 assert den==24**3*4**8
 assert all(np.max(abs(a))<=16*den for a in O)
 return H,O,den

def s2_masks(a,b,c,d):return (1<<(a//4))^(1<<(b//4))^(1<<(4+a%4))^(1<<(4+b%4))^(1<<(4+c//4))^(1<<(4+d//4))^(1<<(8+c%4))^(1<<(8+d%4))

def main():
 H,raw,den=raw_gram()
 mult=np.array([1+(a!=b)for a,b in D],np.int64)
 mult=(mult[:,None]*mult[None,:]).reshape(-1)
 cofs=[];keys=[];elig=[];dweight=[];weights=[]
 def packed(a,b):
  a,b=np.broadcast_arrays(a,b)
  s=np.sort(np.array([a//16,a%16,b//16,b%16]),axis=0)
  return s[0]*4096+s[1]*256+s[2]*16+s[3]
 def even_distinct(a,b):return (a[:,None]==b[:,None])&(a[None,:]==b[None,:])&(a[:,None]!=a[None,:])
 for h,r in zip(H,raw):
  a,b=P[h//M].T;c,d=P[h%M].T
  w=mult[h][:,None]*mult[h][None,:]
  cofs.append((r*w).reshape(-1));dweight.append(w.reshape(-1))
  keys.append((packed((16*a+b)[:,None],(16*a+b)[None,:])*65536+packed((16*c+d)[:,None],(16*c+d)[None,:])).reshape(-1))
  o=~(even_distinct(a,b)|even_distinct(c,d));elig.append(o.reshape(-1))
  m=s2_masks(*(x[0]for x in [a,b,c,d]));k=((int(m)&15).bit_count()//2, (int(m)>>4&15).bit_count()//2, (int(m)>>8).bit_count()//2)
  # Within this parity block every eligible ordered factorization is assigned the same rational multiplier to G.
  weights.append(LAMBDA[KEYS.index(k)])
 V=np.concatenate(keys);mon,ix=np.unique(V,return_inverse=True)
 numer=np.zeros(len(mon),np.int64);norm=numer.copy()
 counts=np.bincount(ix,minlength=len(mon));assert np.max(counts)<=36
 np.add.at(numer,ix,np.concatenate(cofs));
 amt=np.concatenate([q*b for q,b in zip(weights,elig)])
 np.add.at(norm,ix,amt*np.concatenate(dweight));assert np.min(norm)>0
 offset=np.r_[0,np.cumsum([len(x)for x in keys])]
 # This allocation leaves every coefficient exactly unchanged: each ordered split
 # carries its multiplicity m_i*m_j in the polynomial, and norm[mon] is precisely
 # the sum of those multiplicity times allocation weights (including zero weights).
 cap_n,cap_d=43,64
 SCALE=2**46;L=2**23; p=0;margins=[]
 numer=numer.astype(object);norm=norm.astype(object)
 for j,h in enumerate(H):
  I=ix[offset[j]:offset[j+1]]; a=(amt[offset[j]:offset[j+1]].astype(object)*numer[I]*SCALE)//(den*norm[I])
  a=np.asarray(a,dtype=np.int64).reshape(len(h),len(h))
  assert (a==a.T).all() and np.max(abs(a))<16*SCALE
  target=-a.copy();target[np.diag_indices(len(h))]+=((cap_n*SCALE)//cap_d)//mult[h]
  lt=np.linalg.cholesky(target.astype(float)/SCALE - np.eye(len(h))*0.0001)
  assert np.max(abs(lt))<8
  l=np.rint(lt*L).astype(np.int64)
  assert all(sum(int(z)**2 for z in row)<32*SCALE for row in l)
  r=target-l@l.T
  assert (r==r.T).all() and np.max(abs(r))<SCALE//1024
  dd=(2*np.diag(r)-abs(r).sum(axis=1));assert dd.min()>len(h) # division flooring costs at most 1 per entry, hence norm<=len(h)
  margins.append(int(dd.min()-len(h)))
 out=dict(dimension=sum(map(len,H)),blocks=len(H),largest_block=max(map(len,H)),
          integer_denominator=den,spectral_upper=f'{cap_n}/{cap_d}', polynomial_monomial_keys=len(mon),
          polynomial_nonzero=int(np.count_nonzero(numer)),max_ordered_splits=int(max(counts)),
          other_rounding='entry truncation dominated by diagonal-dominance interval slack',
          min_integer_residual_margin=min(margins),allocation_weights=list(zip(KEYS,LAMBDA)))
 print(json.dumps(out),flush=True);Path('verify-D829-global-quartic-gram.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
