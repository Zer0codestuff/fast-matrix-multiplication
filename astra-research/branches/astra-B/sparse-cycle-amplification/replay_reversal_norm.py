"""Finite exact norm checks, quotient ledger, and full h=3 physical replay."""
from itertools import product
from pathlib import Path
import json
from replay_exact_shared_error import GF
from replay_reciprocal_orbit import finite,S,F,signed,nmul
HERE=Path(__file__).parent
def submod(A,B,p):
 return [(a-b)%p for a,b in zip(A,B,strict=True)]
def normpoly(z,p):
 h=len(z);v=[sum(z[i]*z[i+k] for i in range(h-k))%p for k in range(h)]
 ans=[v[0]]+[0]*(h-1);C0=[2%p]+[0]*(h-1)
 C1=([0,1]+[0]*h)[:h]
 for i in range(1,h):
  ans=[(a+v[i]*b)%p for a,b in zip(ans,C1,strict=True)]
  C0,C1=C1,submod(([0]+C1)[:h],C0,p)
 return tuple(ans)
def check(n):
 G=GF(n);q=G.q;f=[G.enc(z[::-1])for z in G.D];S0=set(f)
 assert len(S0)==q
 target={G.mul(z,f[z]) for z in range(q)}
 poly={normpoly(z,3)for z in G.D}
 assert len(target)<=len(poly)
 theta=3 if n>1 else 1; th=1;ti=G.inv(theta);si=G.add(theta,ti)
 for _ in range(n-1):th=G.mul(th,theta)
 def ev(g):
  ans=0
  for c in g[::-1]:ans=G.add(G.mul(ans,si),c)
  return G.mul(ans,th)
 assert {ev(g) for g in poly}==target
 seen=bytearray(q*q);B=0
 for a in range(q):
  ds=set()
  for c in range(a+1,q):
   t=G.sub(a,c);d=G.mul(t,f[t]);assert d
   ds.add(d)
   i,j=a*q+f[c],c*q+f[a]
   assert i!=j and not seen[i] and not seen[j]
   seen[i]=seen[j]=1
  B+=q*len(ds)
 assert all(bool(seen[a*q+x])==(x!=f[a]) for a,x in product(range(q),repeat=2))
 assert sum(seen)==q*(q-1)
 total=3*q*q*(q-1)//2+2*q*q+2*B
 phys=0
 if q<=27:
  import random
  rng=random.Random(4373)
  A,V=[[tuple(rng.randint(-6,6)for _ in range(4))for k in range(2*q*q)]for t in range(2)]
  assert nmul(A[0],V[0])!=nmul(V[0],A[0])
  central={};cache={};out={}
  for a,b in product(range(q),repeat=2):
   x=f[a];y=G.add(G.mul(a,x),b);i=2*(a*q+b);j=2*(x*q+y)
   P=nmul(A[i],V[j]),nmul(A[i+1],V[j+1])
   central[a,b]=P
   out[a,b,x]=signed((1,1),P)
  for a,c in product(range(q),repeat=2):
   if not a<c:continue
   x,w=f[c],f[a];d=G.mul(G.sub(a,c),f[G.sub(a,c)])
   for b in range(q):
    y=G.add(G.mul(a,x),b);e=G.sub(y,G.mul(c,x));v=G.add(G.mul(c,w),e)
    assert v==G.sub(G.add(G.mul(a,w),b),d)
    i,j,k,l=2*(a*q+b),2*(c*q+e),2*(x*q+y),2*(w*q+v)
    U=(*A[i:i+2],*A[j:j+2]);W=(*V[k:k+2],*V[l:l+2])
    if (a,b,d) not in cache:
     cache[a,b,d]=[nmul(signed(X,U),signed(Y,W))for X,Y,Z in F]
    P=[nmul(signed(X,U),signed(Y,W))for X,Y,Z in S[:3]]+list(central[c,e])+cache[a,b,d]
    assert (a,b,x) not in out and (c,e,w) not in out
    out[a,b,x]=signed([T[2][0]for T in S+F],P);out[c,e,w]=signed([T[2][2]for T in S+F],P)
  assert len(cache)==B and len(out)==q**3
  for a,b,x in product(range(q),repeat=3):
   y=G.add(G.mul(a,x),b);i,j=2*(a*q+b),2*(x*q+y)
   assert out[a,b,x]==signed((1,1),(nmul(A[i],V[j]),nmul(A[i+1],V[j+1])))
  phys=len(out)
 old=2*q**3-(q**3-q*q)//6
 return dict(h=n,q=q,polynomial_norm_count=len(poly),field_norm_image_count=len(target),
  physical_checks=phys,quotient_checks=q*q,terminal_banks=B,products=total,old=old,gain=old-total)
def main():
 import sys
 assert finite()
 out=[]
 for n in map(int,sys.argv[1:] or [1,2,3,4,5,6]):
  z=check(n);print(z,flush=True);out.append(z)
 (HERE/'REVERSAL-NORM-DUAL-BANKS-EXACT-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
