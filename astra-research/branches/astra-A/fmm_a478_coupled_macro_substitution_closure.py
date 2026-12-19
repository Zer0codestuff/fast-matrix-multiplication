"""Certified closure for all small corresponding four-core packets over F2."""
from pathlib import Path
from itertools import combinations
from collections import Counter
from functools import lru_cache
import argparse,json,math
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix,xor,mul,koszul

def compact(xs):
 B={};C=[]
 for x in xs:
  y=x;c=0
  while y:
   i=y.bit_length()-1
   if i not in B:B[i]=(y,1<<len(B));break
   b,k=B[i];y^=b;c^=k
  if y:c^=B[y.bit_length()-1][1]
  C.append(c)
 return len(B),C

def rows(A,B,d,q):
 return [xor(sum(y<<(q*j)for j in ix(x1))for x,x1,y in zip(A[0],B[0],B[1])if x>>i&1)for i in range(d)]

def flat(A,D):
 R=[]
 for i in range(3):
  j=(i+1)%3;k=(i+2)%3;R.append(rank(rows([A[i]],[A[j],A[k]],D[i],D[k])))
 return R

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--max',type=int,default=8);p.add_argument('--old',type=Path);p.add_argument('--comm-limit',type=int,default=48);a=p.parse_args();obj=json.loads(a.source.read_bytes());T=obj['cores'][3]['canonical_slots'];D0=(6,9,6);B=tuple(zip(*T));out=[];N=(4,3,4);freq=Counter();K={};F={};
 old={}if a.old is None else {tuple(x['slots']):x for x in json.loads(a.old.read_bytes())['results']}
 @lru_cache(None)
 def fspan(m):
  S=list(ix(m));return [rank([b[i]for i in S])for b in B]
 def closure(ids,m):
  k=len(ids);A=[[b[i]for i in ids]for b in B];D=fspan(m);Y=[compact(x)[1]for x in A];R=flat(Y,D);F[m]=R
  best,pre=max((N[i]*R[i],i)for i in range(3));assert best<=4*k
  E=[best,['ordinary',pre]]
  if E[0]==4*k:return E
  O=old.get(ids)
  if O and O['certified']>E[0]:E=[O['certified'],['prior_exterior',O['certificate']]]
  if E[0]==4*k:return E
  def walk(h):
   nonlocal E
   g=m^h;Q=fspan(h);P=fspan(g);R0=F[g];C=K[g]
   if C[0]+max(max(N[i]*(R[i]-R0[i])for i in range(3)),0)<=E[0]:return
   for j in range(3):
    if Q[j]+P[j]!=D[j]:continue
    for i in range(3):
     if i==j:continue
     z=C[0]+N[i]*(R[i]-R0[i]);
     if z>E[0]:E=[z,['substitution',j,i,list(ix(h))]];assert z<=4*k
  for t in ids:
   walk(1<<t)
   if E[0]==4*k:return E
  if k>=6:
   for ids0 in combinations(ids,2):
    walk(sum(1<<i for i in ids0))
    if E[0]==4*k:return E
  if D[0]==D[2] and D[0]+(D[0]//2)*2>=k and D[0]>1:
   d=D[0];U,V,W=Y;C=[];L=[]
   for z in range(1,1<<D[1]):
    z0=tuple(xor(w for u,v,w in zip(U,V,W)if ((v&z).bit_count()&1)and u>>i&1)for i in range(d));C.append(z0)
    if rank(z0)==d:L.append(z)
   for t in L[:5]:
    A0=C[t-1];D1={xor(A0[i]for i in ix(x)):x for x in range(1<<d)};inv=[D1[1<<i]for i in range(d)];H=[mul(inv,c)for c in C[:a.comm_limit]]
    for i,j in combinations(range(len(H)),2):
     r=rank([x^y for x,y in zip(mul(H[i],H[j]),mul(H[j],H[i]))]);s=4*d+2*r;
     if s>E[0]:E=[s,['commutator',t,i+1,j+1,r]];assert s<=4*k
     if E[0]==4*k:return E
  return E
 for k in range(1,a.max+1):
  for ids in combinations(range(len(T)),k):
   m=sum(1<<x for x in ids);b=closure(ids,m);K[m]=b;out.append([list(ids),F[m],b]);freq[k,b[1][0],b[0]==4*k]+=1
  print(k,[(mode,good,z)for(w,mode,good),z in freq.items()if w==k],flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),existing=str(a.old),max=a.max,counts=[[*k,z]for k,z in freq.items()],records=out,scope='For one same-type compression across all blocks, its kernel kills the removed factors and is injective on the retained factors. Substitution gain in a different mode equals lost actual flattening rank times its block dimension (four private U/W, three shared V). Exact commutator restrictions and existing local exterior certificates handle balanced kernels. All scores are lower bounds over F2; no scope beyond aligned subsets.'),fp,separators=(',',':'));fp.write('\n')
if __name__=='__main__':main()
