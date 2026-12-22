#!/usr/bin/env python3
"""D838 exact marked sixth-power bound: weighted quartic Gram sectors + Bernstein coverage."""
from verify_D827_DPS48_exact_fourth_twirl import set_up, transposition, apply, perms, D, P, M, load, np, sms, Path, json, product
from fractions import Fraction as Q
from math import comb,lcm
from collections import Counter

def raw_gram(tag0,tag1):
 H,K,J=set_up();T=load();I=list(range(4));
 U,B,W=[np.array([v[i] for v in T],object) for i in range(3)]
 for Z in [U,4*B,4*W]:assert all(x.denominator==1 for x in Z.flat)
 U=np.asarray(U,np.int64);B=np.asarray(4*B,np.int64)
 # load() stores the cyclic CA leg; reconstruct in physical output A-row/B-col order.
 W=np.asarray(4*W[:,[4*q+p for p,q in product(range(4),repeat=2)]],np.int64)
 assert (W==np.array(sms(Path("d801-dps-public-4x4x4-accurate_P.sms")),float).T*4).all()
 urows=(U.reshape(48,4,4)**2).sum(axis=2);vcols=(B.reshape(48,4,4)**2).sum(axis=1)
 n0=urows.sum(axis=1);n1=vcols.sum(axis=1)
 U=U[:,P[:,0]]*U[:,P[:,1]];B=B[:,P[:,0]]*B[:,P[:,1]]
 A=[np.zeros((len(h),len(h)),np.int64)for h in H]
 for p,q in product(range(4),repeat=2):
  F=perms(transposition(0,p),I,transposition(0,q))
  w=W[:,4*p+q]**6*(urows[:,p] if tag0 else n0-urows[:,p])*(vcols[:,q] if tag1 else n1-vcols[:,q])
  for a,h in zip(A,H):
   b=F[h]; X=U[:,b//M]*B[:,b%M]
   a+=X.T@(w[:,None]*X)
 assert max(np.max(abs(a)) for a in A)<(1<<44)
 den=16*4**12
 # Reynolds over the physical output stabilizer: factor Sn into right (or left) transposition cosets.
 for axis,begin in [(0,1),(1,0),(2,1)]:
  for end in range(begin+1,4):
   R=[a.copy() for a in A]
   for pos in range(begin,end):
    z=[I,I,I];z[axis]=transposition(pos,end)
    for a,b in zip(R,apply(A,H,K,J,perms(*z))):a+=b
   A=R;den*=end-begin+1
 assert den==16*864*4**12
 mult=np.array([1+(a!=b)for a,b in D],np.int64)
 mult=(mult[:,None]*mult[None,:]).reshape(-1)
 return H,A,den,mult

def gram(tag0,tag1):
 H,raw,den,mult=raw_gram(tag0,tag1);assert den==27*2**33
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
 return H,B0,16*den,mult
def certify(H,G,den,mult):
 assert den==27*2**37
 marka=((P//4)==0).sum(axis=1);markb=((P%4)==0).sum(axis=1)
 blocks=[];marks=[];cube=[]
 for h,g in zip(H,G):
  S=3*marka[h//M]+markb[h%M];mu=mult[h];f=np.sqrt(mu)
  assert (g==g.T).all() and np.max(abs(g))<=16*den
  g0=(f[:,None]*g*f[None,:])/den
  I=[np.flatnonzero(S==j) for j in range(9)];marks.append((I,mu,S))
  blocks.append(g0)
 ceilings=np.zeros((9,9),np.float64)
 for p in range(9):
  for q in range(p,9):
   for g,(I,mu,S) in zip(blocks,marks):
    m=g[np.ix_(I[p],I[q])]
    if not m.size or not np.any(m):continue
    if (p//3-q//3)%2 or (p%3-q%3)%2:
      raise AssertionError('not same marked-sign character')
    z=np.linalg.eigvalsh(m)[-1] if p==q else np.linalg.svd(m,compute_uv=False)[0]
    ceilings[p,q]=max(ceilings[p,q],z)
   ceilings[q,p]=ceilings[p,q]
 P0=np.ceil(ceilings*10000).astype(np.int64)+2;tests=0;min_marg=10**30
 SCALE=2**52;L=2**26
 for p in range(9):
  for q in range(p,9):
   if (p//3-q//3)%2 or (p%3-q%3)%2:
    assert ceilings[p,q]==0
    P0[p,q]=P0[q,p]=0;continue
   cap=int(P0[p,q])
   for g,(I,mu,S) in zip(G,marks):
    m=g[np.ix_(I[p],I[q])]
    if not m.size or not np.any(m):continue
    if p==q:
     A=m.copy();w=mu[I[p]]
    else:
     A=np.block([[np.zeros((m.shape[0],m.shape[0]),np.int64),m], [m.T,np.zeros((m.shape[1],m.shape[1]),np.int64)]])
     w=np.r_[mu[I[p]],mu[I[q]]]
    n=len(w);tar=-A*2**15
    diag=np.array([(cap*27*SCALE)//(10000*int(z))for z in w],np.int64)
    # diag has been rounded down, so a positive residual proves the exact cap.
    tar[np.diag_indices(n)]+=diag
    fac=np.linalg.cholesky(tar.astype(float)/SCALE - np.eye(n)*1e-5)
    assert np.max(abs(fac))<8
    fac=np.rint(fac*L).astype(np.int64)
    assert all(sum(int(z)**2 for z in row)<32*SCALE for row in fac)
    r=tar-fac@fac.T
    assert (r==r.T).all() and np.max(abs(r))<SCALE//1024
    dd=(2*np.diag(r)-abs(r).sum(axis=1));assert dd.min()>0
    min_marg=min(min_marg,int(dd.min()));tests+=1
 return P0.tolist(),tests,min_marg

def poly_product(a,b):
 out=[Q(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):out[i+j]+=x*y
 return out

def energy_pair(a,b):
 if a==1 or b==1:
  assert a==b==1
  return [Q(0),Q(2),Q(-2)]
 return poly_product([Q(1),Q(-1)]if a==0 else [Q(0),Q(1)],[Q(1),Q(-1)]if b==0 else [Q(0),Q(1)])

def poly_for(C):
 out=[[Q(0)]*3 for _ in range(3)]
 for p in range(9):
  for q in range(9):
   if C[p][q]:
    x=energy_pair(p//3,q//3);y=energy_pair(p%3,q%3)
    for i,a in enumerate(x):
     for j,b in enumerate(y):out[i][j]+=Q(C[p][q],10000)*a*b
 return out

def bernstein(H,qa,qb):
 P0=[[Q(0)]*4 for _ in range(4)]
 for a,b in product(range(2),repeat=2):
  for i,j,r,s in product(range(3),range(3),range(2),range(2)):
   x=qa-1 if r else 1;y=qb-1 if s else 1
   P0[i+r][j+s]+=x*y*H[2*a+b][i][j]/(qa**a*qb**b)
 return tuple(sum(Q(comb(i,k)*comb(j,l),comb(3,k)*comb(3,l))*P0[k][l]for k in range(i+1)for l in range(j+1))for i,j in product(range(4),repeat=2))

def split1(f):
 a,b,c,d=f; m=a+3*b+3*c+d
 return (8*a,4*(a+b),2*(a+2*b+c),m), (m,2*(b+2*c+d),4*(c+d),8*d)

def split(z):
 L=[split1(z[i:i+4])for i in range(0,16,4)];Y=[]
 for p in (0,1):
  T=[split1(tuple(L[i][p][j]for i in range(4)))for j in range(4)]
  for q in (0,1):Y.append(tuple(T[j][q][i]for i,j in product(range(4),repeat=2)))
 return Y

def cover(H,lim=Q(99,100)):
 weights=list(map(Q,('1/8','1/5','1/4','3/10','2/5','1/2','3/4','1','3/2','2','3','4','8'))); choices=list(product(weights,repeat=2))
 BS=[bernstein(H,a,b)for a,b in choices];scale=lcm(*(q.denominator for v in BS for q in v))
 stack=[(0,scale,[(i,tuple(int(a*scale)for a in x))for i,x in enumerate(BS)])];hist=Counter();depth=0;nodes=0;win=Counter();floor=None
 while stack:
  d,den,L=stack.pop();depth=max(depth,d);nodes+=1
  t=min(L,key=lambda r:max(r[1]))
  if max(t[1])*lim.denominator<=lim.numerator*den:
   hist[d]+=1;win[t[0]]+=1
   margin=lim-Q(max(t[1]),den);floor=margin if floor is None else min(floor,margin)
   continue
  assert d<14
  children=[[],[],[],[]]
  for j,v in L:
   if min(v)*lim.denominator>lim.numerator*den:continue
   for c,z in enumerate(split(v)):children[c].append((j,z))
  assert all(children)
  stack.extend((d+1,den*64,x)for x in children)
 assert sum(Q(n,4**d)for d,n in hist.items())==1
 return dict(bound=str(lim),leaf_square_levels=dict(sorted(hist.items())),nodes=nodes,max_depth=depth,
             min_exact_slack=str(floor),winning_pairs=[[str(choices[j][0]),str(choices[j][1]),n]for j,n in sorted(win.items())])

def main():
 Cs=[];P=[]
 for a,b in product(range(2),repeat=2):
  H,G,den,mult=gram(a,b);C,t,margin=certify(H,G,den,mult)
  P.append(dict(flags=[a,b],certificate_checks=t,min_positivity_margin=margin,ceilings_in_10000ths=C))
  Cs.append(poly_for(C));print('flag',a,b,t,margin,flush=True)
 assert Q(39,40)**96*8<1
 out=dict(proof=P,bernstein=cover(Cs,Q(39,40)),entry_root_lower="289/48"); print(json.dumps(out['bernstein']),flush=True)
 Path('verify-D838-marked-sixth-continuum.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
