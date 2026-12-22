"""A2005: focus the fourteen unresolved 25-product packets on actual
small residual cores and true projected rank-one slice pins."""
from pathlib import Path
import collections as co,itertools as it,math,json,time
from fractions import Fraction as Q
import numpy as np
from flint import fmpq as Q0,fmpq_mat as M
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue

P=1009
def cast(x):return x.numerator*pow(x.denominator,-1,P)%P
def vectors(n):
 # Complete through support three in every box, plus all small sign
 # rays for d<=8. This is a finite pilot, not a rank-one locus proof.
 for s in range(1,n+1 if n<=8 else 4):
  for I in it.combinations(range(n),s):
   for b in it.product((1,-1),repeat=s-1):
    z=[0]*n
    for i,x in zip(I,(1,*b)):z[i]=x
    yield z
def rankone(T,d,h):
 a,b=(h+1)%3,(h+2)%3;n,m,k=d[h],d[a],d[b]
 A=np.zeros((n,m,k),dtype=np.int64)
 D=[M(m,k)for _ in range(n)]
 for t,z in T.items():A[t[h],t[a],t[b]]=cast(z);D[t[h]][t[a],t[b]]=Q0(str(z))
 J=[];V=list(vectors(n))
 for step in range(0,len(V),256):
  G=V[step:step+256];Z=(np.asarray(G)@A.reshape(n,-1)).reshape(len(G),m,k)%P
  for f,W in zip(G,Z):
   i,j=np.where(W)
   if len(i)and np.any((W*W[i[0],j[0]]-W[:,j[0],None]*W[None,i[0],:])%P):continue
   K=sum((x*M0 for x,M0 in zip(f,D)),M(m,k))
   if K.rank()!=1:continue
   u,v=next((x,y)for x,y in it.product(range(m),range(k))if K[x,y])
   X={i:Q(str(K[i,v]))for i in range(m)if K[i,v]};Y={j:Q(str(K[u,j]/K[u,v]))for j in range(k)if K[u,j]}
   J.append((f,{a:X,b:Y}))
 return J
def cut(T,h,v):
 p=min(v);A=co.defaultdict(Q)
 for k,x in T.items():
  if k[h]!=p:A[k]+=x;continue
  for j,q in v.items():
   if j!=p:
    t=list(k);t[h]=j;A[tuple(t)]-=x*q/v[p]
 return compact({k:w for k,w in A.items()if w})
def check(T,d,target):
 n=max(d);proof=['flattening',n]
 for h in sorted(range(3),key=lambda j:d[j]):
  for p in (1,2,3):
   if p>=d[h]or math.comb(d[h],p)*d[(h+1)%3]>700:continue
   z,k=koszul(T,d,h,p)
   if z>n:n=z;proof=['Koszul',h,p,k]
   if n>=target:return n,proof
 if n<target:
  z,k=commutator(T,d,target)
  if z>n:n=z;proof=['commutator',k]
 return n,proof
def main():
 S,*_=frame();Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'))
 K=[[ [decode(w)for w in f]for f in Z[k]]for k in('core_original','core_new')]
 R=[];deadline=time.monotonic()+80
 for row in json.load(open('FMM-A2004-aligned-23-pair-neighbor-frontier-result.json'))['cases']:
  if row['lower']!=24:continue
  if time.monotonic()>deadline:break
  J=row['extra'];L=[]
  for u,U in sorted(enumerate(row['actual']),key=lambda z:-len(z[1]['walk'])):
   assert len(U['groups'])==1
   F=K[u]+[S[i]for i in J]
   ids=U['groups'][0];r=len(ids);T,d=compact(tensor([F[i]for i in ids]))
   C=[];C0=set();proof=None
   for h in sorted(range(3),key=lambda j:d[j]):
    if time.monotonic()>deadline:break
    for f,X in rankone(T,d,h):
     for b,v in X.items():
      Z,d0=cut(T,b,v);key=tuple(sorted(Z.items()))
      if key in C0:continue
      C0.add(key);x,w=check(Z,d0,r-1)
      C.append(dict(read=h,read_f=f,kill=b,killed_ray=[[i,str(q)]for i,q in sorted(v.items())],shape=d0,lower=x,proof=w))
      if x>=r-1:proof=C[-1];break
     if proof:break
    if proof:break
   print(J,u,'r',r,'d',d,'tests',len(C),'max',max([x['lower']for x in C]+[0]),'exact closure',bool(proof),flush=True)
   L.append(dict(chart=u,steps=len(U['walk']),residue_ids=ids,shape=d,r=r,tested=len(C),proof=proof,
                 best=sorted(C,key=lambda q:q['lower'],reverse=True)[:3]))
   if proof:break
  R.append(dict(I=J,charts=L))
 with Path('FMM-A2005-KW25-small-exact-pin-geometry-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
