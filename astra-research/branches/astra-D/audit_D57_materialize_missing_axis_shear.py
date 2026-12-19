"""Physical FMMQ1 32x64x59 archive for the D57 missing-axis gauge; read two pinned E leaves only."""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import accumulate,product
from math import gcd,lcm
from pathlib import Path
import gzip,hashlib,sys,json,time
from audit_D57_common_group_missing_axis_shear import changed,verify
from audit_D57_common_group_missing_axis import Q,A,D,groups,S
from audit_E_F03_common_factor import E,profile
from audit_D43_materialize_dyadic_6d_witness import save
from verify_tensor import read as brentread
F=Fraction
LEAF={
 (16,16,16):('16x16x16_m2228_Q_even_F07-inner-LITA.txt.gz','6835b8999a4e9b3120bb0b31698a6111092f9d782a8e853c46afdba188798829'),
 (16,16,17):('16x16x17_m2385_Q_odd_LITA_successive_defect_fill.txt.gz','7fdbdef3df5c85f46ca96cc4873f5800783134500ae1c54204ffaea30c9a29c4')}

def readleaf(K):
 name,sha=LEAF[K];d,R,ring,layout,sig=brentread(E/name);assert d==K and sig==sha and layout=='trace'
 # verify_tensor.read preserves the native trace order of FMMQ1 when layout='trace'.
 return [(w,(X,Y,Z))for w,X,Y,Z in R]

def group_maps(T,g,W,offs,shape,clip):
 common=T[g[0]][0];q=gcd(*(int(v)for v in common.values()));assert q and all(F(v).denominator==1 for v in common.values());q=q if common[min(common)]>0 else -q;common={i:F(v,q)for i,v in common.items()};co=[]
 for z in g:
  A0=T[z][0];k=min(common);t=F(A0[k])/common[k];assert t.denominator==1 and {i:F(v,t)for i,v in A0.items()}==common;co.append(t)
 H=[(z,c)for z in g for c in range(clip[z][2])];K=(max(clip[z][0]for z in g),max(clip[z][1]for z in g),len(H))
 def embed(j,S,x,y,c=1):
  k=(j+1)%3;Q=tuple(sorted((((offs[j][h]+x)*shape[k]+offs[k][i]+y),v*c)for (h,i),v in S.items()if x<W[j][h] and y<W[k][i]))
  assert all(F(v).denominator==1 for i,v in Q)
  return tuple((i,int(v))for i,v in Q)
 M=[[],[],[]]
 for x,y in product(range(K[0]),range(K[1])):M[0].append(embed(0,common,x,y))
 for x,(z,y) in product(range(K[1]),H):M[1].append(embed(1,T[z][1],x,y)if x<clip[z][1]else())
 for (z,x),y in product(H,range(K[0])):M[2].append(embed(2,T[z][2],x,y,co[g.index(z)])if y<clip[z][0]else())
 return K,M

def emit(leaves,mapping,skip_zero=False):
 for w,S in leaves:
  V=[]
  for X,M in zip(S,mapping,strict=True):
   R=defaultdict(int)
   for i,z in X:
    for j,c in M[i]:R[j]+=z*c
   T=sorted((j,z)for j,z in R.items()if z)
   if not T and skip_zero:break
   assert T
   d=gcd(*(z for j,z in T));d=d if T[0][1]>0 else -d;V.append(tuple((j,z//d)for j,z in T));w*=d
  if len(V)==3:yield w,tuple(V)

def main():
 t=time.time();a,b,h=6,1,F(1);W=[[16,16],[16]*4,[8,9,9,8,8,9,8]];T=changed(a,b,h)
 M=tuple(map(sum,W));assert M==(32,64,59);V=profile(T,W);B=[list(accumulate((0,*x)))for x in W];L={K:readleaf(K)for K in LEAF};H=[]
 assert verify((a,b,h))==3136
 for g in groups:
  K,X=group_maps(T,g,W,B,M,V);H.append((g,K,X))
 assert Counter(K for g,K,X in H)=={(16,16,16):3,(16,16,17):20}
 rr=sum(len(L[K])for g,K,X in H);assert rr==54384
 name=f'32x64x59_m{rr}_Q_D57-ragged-missing-axis-shear';N=[];D0=1
 def rows():
  nonlocal D0
  for g,K,X in H:
   m=0
   for w,U in emit(L[K],X):D0=lcm(D0,w.denominator);m+=1;yield w,U
   assert m==len(L[K]);N.append(dict(pair=g,leaf_dims=K,types=LEAF[K],raw_widths=[V[i]for i in g],active=m));print(g,K,m,time.time()-t,flush=True)
 sig=save(D/(name+'.txt.gz'),M,rr,rows());assert sum(z['active']for z in N)==rr
 J=dict(orientation=M,rank=rr,outer_source=S['file'],ga=dict(row=a,col=b,t=str(h),det=1),partitions=W,outer_coefficients=3136,groups=N,artifact=name+'.txt.gz',sha256_uncompressed=sig,clearing_D=D0,seconds=time.time()-t)
 (D/(name+'-certificate.json')).write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k!='groups'},flush=True)
if __name__=='__main__':main()
