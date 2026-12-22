#!/usr/bin/env python3
"""Exact local forcing covariance with all signed cross-term contributions."""
from verify_D827_DPS48_finite_precision_fourth_moment import trace, root_cap
from verify_D825_DPS48_random_signed_orientation_variance import Q, Path, json, np, product, vvmap, run
from flint import fmpz_mat

def asints(L, extra=0):
 den=max(Q(x).denominator for r in L for x in r)
 den=max(den,extra)
 assert den.bit_count()==1
 M=[[int(Q(x)*den)for x in r]for r in L]
 assert all(Q(z,den)==x for r,c in zip(L,M)for x,z in zip(r,c))
 return M,den

def imat(N):return np.array(fmpz_mat(N).tolist(),object)

def cov(A,O,n,u):
 # Covariance output matrix coefficients in two input indices (both orders).
 M=[]
 for z,h in A:
  zz=[a*b for a in z for b in z];assert len(zz)==n*n
  for k,w in h.items():
   t=w*w
   for i,x in enumerate(M[k]):
    if x:zz[i]+=t*x
  M.append([x*u*u for x in zz])
 # exact ideal contribution, also used to subtract the true already-computed products.
 U=[z for z,_ in O];R=[[h.get(i,Q(0))for _,h in O]for i in range(len(A))]
 P0=[np.outer(l,r).reshape(-1).tolist()for l,r in product(np.array(U,object).T,repeat=2)]
 n0=max(Q(z).denominator for r in P0 for z in r)
 M0,den0=asints(list(zip(*M)),extra=n0);R0,den1=asints([np.outer(z,z).reshape(-1).tolist()for z in R]);den=den0*den1
 E0,t0=asints(P0,extra=den);assert t0==den
 T0=np.asarray(E0,object);T1=imat(fmpz_mat(M0)*fmpz_mat(R0))
 return T0+T1,T0,den

def quartets():
 # rows indexed by local outer (i,l), then the four surviving inner configurations.
 out=[];counts=[]
 for i,l,k in product(range(4),range(4),range(4)):
  ix=[]
  for j,h in product(range(4),repeat=2):
   if (j==h)!=(k==0):continue
   if k==0 or k==1:
    x,y,xp,yp=j,j,h,h
   elif k==2:
    x,y,xp,yp=j,h,j,h
   else:
    x,y,xp,yp=j,h,h,j
   left=16*(4*i+x)+(4*i+xp);right=16*(4*y+l)+(4*yp+l)
   ix.append((left,right))
  out.extend(ix);counts.append(len(ix))
 return out,counts

def average(FT):
 def eig(a,b,c,d):return a+3*b,a-b,c+d,c-d
 # FT is (16 local output x, 16 local outer input (i,l), 4 configuration types).
 F=list(eig(*(sum(FT[:, :,j].flat)/16 for j in range(4))))
 C=[]
 for rr,cc in product(range(2),repeat=2):
  c=[Q(0)]*4
  for x in range(16):
   p,q=divmod(x,4)
   I=[4*i+j for i,j in product(range(4),repeat=2)if ((i==p)==bool(rr) and (j==q)==bool(cc))]
   for z in range(4):c[z]+=sum(FT[x,i,z]for i in I)/(16*len(I))
  C.append(list(eig(*c)))
 assert min(F)>=0 and min(z for r in C for z in r)>=0
 return F,C

def one(u,texts,G,O):
 A0,A1,da=cov(G[0],O[0],16,u);B0,B1,db=cov(G[1],O[1],16,u)
 x,c=quartets();ai,bi=map(np.array,zip(*x));AB=A0[ai]*B0[bi];DE=AB-A1[ai]*B1[bi]
 outputs,_=vvmap(texts[2],48,16,u)
 U0,da0=asints([[x for r in M for x in r]for _,_,M in outputs]);W0,db0=asints([np.outer(z,z).reshape(-1).tolist()for z,_,_ in outputs]);den=max(da0,db0)*da*db
 rows=(np.array(U0,object)*(max(da0,db0)//da0)).tolist();cols=(np.array(W0,object)*(max(da0,db0)//db0)).tolist()
 # The exact-product component is tested against the matrix-product Gram,
 # and the terms containing input innovations against the diagonal-coordinate
 # Gram. They are distinct in block dimensions above one. Bound each after twirl.
 OUT=[]
 P0=fmpz_mat(rows)
 for ans in [imat(P0*fmpz_mat((AB-DE).T.tolist())),imat((P0+fmpz_mat(cols))*fmpz_mat(DE.T.tolist()))]:
  F=np.empty((16,16,4),object);sta=0
  for j,k in enumerate(c):
   s=ans[:,sta:sta+k].sum(axis=1);sta+=k
   F[:,j//4,j%4]=[Q(int(y),den*k)for y in s]
  assert sta==ans.shape[1]
  OUT.append(average(F))
 return OUT

def main():
 txt=[Path(f'D818-public-accurate48-{tag}.slp').read_text()for tag in 'LRP'];D=[(16,48),(16,48),(48,16)]
 G,O=zip(*(trace(raw,n,r) for raw,(n,r)in zip(txt,D)));table=[]
 for u in [Q(1,1024),Q(1,256),Q(1,16)]:
  Z=[vvmap(x,n,r,u)[0]for x,(n,r)in zip(txt,D)]; fs,hs=run(*Z,u)
  (E0,E1),(P0,P1)=one(u,txt,G,O);HH=[max(e)+max(p)for e,p in zip(E1,P1)]
  h=[max(E0)+max(P0),max(HH)]
  assert all(q<=max(t)for q,t in zip(h,hs))
  f0,f1=[max(t)for t in fs]; F=[max(fs[1][k:k+4])for k in range(0,16,4)]
  ww=[9,3,3,1]
  fp=root_cap(sum(k*z*z for k,z in zip(ww,F)));hp=root_cap(sum(k*z*z for k,z in zip(ww,HH)))
  C0=1+int(root_cap(1+h[0]/(u*u*(f0-1)))); C1=1+int(root_cap(max(Q(1),h[1]/(u*u*(1-f1))))); Cp=1+int(root_cap(max(Q(1),hp/(u*u*(1-fp)))))
  R=dict(u=str(u),old_fixed_entry_H_per_u2=float(max(hs[1])/u**2),new_frobenius_H_per_u2=float(h[0]/u**2),new_fixed_entry_H_per_u2=float(h[1]/u**2),new_variance_profile_H_per_u2=float(hp/u**2),
         C_frobenius=C0,C_entry=C1,C_profile_root=Cp, frobenius_exact_eigenvalues=list(map(str,E0)),frobenius_perturbation_eigenvalues=list(map(str,P0)),fixed_exact_eigenvalues=[list(map(str,g))for g in E1],fixed_perturbation_eigenvalues=[list(map(str,g))for g in P1],fp_exact=str(fp),hp_exact=str(hp))
  table.append(R);print({k:v for k,v in R.items() if not (k.endswith('eigenvalues') or k.endswith('_exact'))},flush=True)
 Path('verify-D842-DPS48-signed-covariance-forcing.json').write_text(json.dumps(table,indent=2)+'\n')
if __name__=='__main__':main()
