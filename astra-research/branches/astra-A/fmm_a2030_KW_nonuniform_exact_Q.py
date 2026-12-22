"""Exact rational fixed-bank optimum, soft restriction of KW 667 archives."""
from collections import Counter
from itertools import product,combinations
from fractions import Fraction as Q
from flint import fmpq as QQ
from pathlib import Path
import math,json,hashlib
from fmm_a2027_KW_nonuniform_sections import components
from fmm_a1984_KauersWood_667_restriction import data,verify,reduced,compress
from fmm_a1991_KW_verify_projection_aware_archives import read

def reduced_rigid(S,h,u):
 # h=1 means B always uses L, C uses coordinate E, and u spans ker L.
 # h=2 means rigid C and free B; transpose the roles of the retractors.
 assert u==1 and h==1
 sol=[]
 for A,B,C in S:
  # LE=I, ker L=span e0, choosing E onto old columns 1...6.
  X=[t[j]for t in (B,C)for j in range(len(t))if j%7!=0]
  P=[list(map(Q,A)),list(map(Q,X[:36])),list(map(Q,X[36:]))]
  if all(P[1]) or any(P[1]):sol.append(P)
 return sol

def update(a,b,c):
 for i,z in b.items():
  t=a.get(i,0)+c*z
  if t:a[i]=t
  else:a.pop(i,None)

def ker(D):
 E={};K=[]
 for j,V in enumerate(D):
  v=V.copy();w={j:Q(1)}
  while v:
   p=max(v)
   if p not in E:E[p]=v,w;break
   a,b=E[p];c=-v[p]/a[p];update(v,a,c);update(w,b,c)
  else:K.append(w)
 return K

def solve(block,K,T,g,limit=250000):
 d=len(K);D={i:tuple(k.get(i,Q(0))for k in K)for i in block}
 H=Counter((D[i],tuple(T[i][g]))for i in block)
 H=sorted(H.items(),key=lambda z:-z[1]);M=len(H)
 if math.comb(M,d)>limit:return None
 best=-1;V=None;cases=0
 X={u0:{i:x for i,x in enumerate(u0)if x}for u0 in D.values()}
 for B in combinations(H,d):
  R={}
  for (x,y),_ in B:
   u=X[x].copy();v={i:-t for i,t in enumerate(y)if t}
   for j in sorted(R,reverse=True):
    if j in u:
     a,b=R[j];c=-u[j]/a[j];update(u,a,c);update(v,b,c)
   if not u:break
   R[max(u)]=u,v
  if len(R)!=d:continue
  y0={}
  for x in D.values():
   if x in y0:continue
   u=X[x].copy();v={}
   for j in sorted(R,reverse=True):
    if j in u:
     a,b=R[j];c=-u[j]/a[j];update(u,a,c);update(v,b,c)
   assert not u
   y0[x]=tuple(-v.get(i,Q(0))for i in range(36))
  z=sum(w for (x,y),w in H if tuple(-t for t in y)==y0[x]);cases+=1
  if z>best:V=y0;best=z
 assert V is not None
 for i in block:T[i][g]=[a+b for a,b in zip(T[i][g],V[D[i]])]
 return dict(slots=len(block),nullity=d,count=cases,removed=best,extra=best-d)

def tensor_brent(T):
 # Independent exact ordered grid, ordinary row-major output.
 R={}
 for U,V,W in T:
  X=[[(i,t)for i,t in enumerate(x)if t]for x in (U,V,W)]
  for (i,u),(j,v),(k,w) in product(*X):
   t=R.get((i,j,k),0)+u*v*w
   if t:R[i,j,k]=t
   else:R.pop((i,j,k),None)
 return R=={(6*i+j,6*j+k,6*i+k):1 for i,j,k in product(range(6),repeat=3)}

def main():
 P=['FMM-A1990-KW-proj-aware-19.txt','FMM-A1984-Lille-KauersWood-667-183-LRP.bz2']+[str(s)for s in Path('.').glob('FMM-A1990-KW-proj-aware-*.txt')if s.name!='FMM-A1990-KW-proj-aware-19.txt']
 R=[];best=999
 for p in P:
  F=data(p,(6,6,7))[0]if p.endswith('.bz2')else read(Path(p))
  T=reduced_rigid(F,1,1);N=len(T);D=[{36*i+j:a*b for i,a in enumerate(t[0])if a for j,b in enumerate(t[1])if b}for t in T]
  K=ker(D);K0=[sum(1<<j for j in t)for t in K];L={x:k for x,k in zip(K0,K)};C=components(K0,T)
  O=[solve(v,[L[k]for k in x],T,2)for v,x in C]
  if any(w is None for w in O):continue
  T=[x for x in T if any(x[2])]
  assert tensor_brent(T)and verify(T,(6,6,6))==0
  opt=len(T)
  exact=[[[QQ(str(z))for z in v]for v in t]for t in T]
  # The first number is the provably optimal width in the fixed U,V
  # dictionary; other-mode re-encoding is just a verified upper bound.
  while True:
   opts=[compress(exact,h)for h in range(3)]
   X=min(opts,key=len)
   if len(X)>=len(exact):break
   exact=X
  assert tensor_brent(exact)
  o=dict(p=p,n=N,bankrank=N-len(K),optimal=opt,after_reencoding=len(exact),cert=O);R.append(o);print(o,flush=True)
  if len(exact)<best:
   best=len(exact);P0=Path(f'FMM-A2030-KW-free-bank-r{best}-exact-Q.json')
   with P0.open('x')as file:json.dump(dict(source=p,products=best,coefficients='Q',orientation='W ordinary output',checked=46656,terms=[[[str(t)for t in x]for x in f]for f in exact]),file,indent=2)
   print('ARTIFACT',best,hashlib.sha256(P0.read_bytes()).hexdigest(),flush=True)
 with Path('FMM-A2030-KW-free-bank-exact-Q-result.json').open('x')as file:json.dump(dict(best=best,rows=R),file,indent=2)
if __name__=='__main__':main()
