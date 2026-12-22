"""Ordered tape, exact quotient and fully lifted Hermitian dual-bank fixtures."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
from replay_exact_shared_error import GF
from replay_reciprocal_orbit import finite,S,F,signed,nmul

HERE=Path(__file__).parent

def setup(n):
 assert n%2==0
 G=GF(n);q=G.q;r=3**(n//2)
 def exp(a,m):
  v=1
  while m:
   if m&1:v=G.mul(v,a)
   a=G.mul(a,a);m//=2
  return v
 bar=tuple(exp(a,r) for a in range(q))
 assert tuple(bar[bar[a]] for a in range(q))==tuple(range(q))
 fix={a for a in range(q) if bar[a]==a}
 assert len(fix)==r
 norm=tuple(G.mul(a,bar[a]) for a in range(q))
 trace=tuple(G.add(a,bar[a]) for a in range(q))
 assert set(norm)<=fix and set(trace)<=fix and all(norm[1:])
 return G,bar,norm,trace

def replay(n):
 G,bar,N,T=setup(n);q=G.q;r=3**(n//2)
 dists=[set()for _ in range(q)];np=0;al=G.add;mi=G.sub;mu=G.mul;ng=G.neg
 seen=bytearray(q*q);tw=tuple(ng(bar[z]) for z in range(q))
 for a,c in product(range(q),repeat=2):
  if a>=c:continue
  x=tw[c];w=tw[a];d=N[mi(a,c)];assert d and tw[w]==a
  dists[a].add(d);np+=1
  i,j=a*q+x,c*q+w
  assert i!=j and not seen[i] and not seen[j]
  seen[i]=seen[j]=1
 assert np==q*(q-1)//2 and sum(seen)==2*np
 assert all(bool(seen[a*q+x])==(a!=tw[x])for a,x in product(range(q),repeat=2))
 banks=q*sum(len(ds) for ds in dists)
 total=3*np*q+2*q*q+2*banks
 cap=3*np*q+2*q*q+2*q*(q-1)*(r-1)
 old=2*q**3-(q**3-q*q)//6
 full=q<=81; ring=q<=81
 if full:
  P=bytearray(q**3);keys=set();center_hits=Counter();outs={}
  A=B=None
  if ring:
   import random
   R=random.Random(307199)
   A,B=[[tuple(R.randrange(-4,5) for j in range(4)) for i in range(2*q*q)]for t in range(2)]
   assert nmul(A[0],B[0])!=nmul(B[0],A[0])
   central={};cache={}
  # Load all central outputs once, sharing P3,P4 with every arm.
  for c,e in product(range(q),repeat=2):
   x=tw[c];y=al(mu(c,x),e);j=(c*q+e)*q+x
   assert not P[j];P[j]=1
   if ring:
    i=2*(c*q+e);k=2*(x*q+y)
    X,Y=(nmul(A[i],B[k]),nmul(A[i+1],B[k+1]))
    central[c,e]=(X,Y);outs[j]=signed((1,1),(X,Y))
  for a,c in product(range(q),repeat=2):
   if not a<c:continue
   x=tw[c];w=tw[a];d=N[mi(a,c)]
   for b in range(q):
    y=al(mu(a,x),b)
    t=ng(al(T[y],N[x]));u=mi(N[a],T[b])
    assert mi(u,t)==d
    e=al(y,N[x]);v=mi(ng(bar[b]),t)
    assert e==mi(ng(bar[y]),t) and v==al(mu(c,w),e)
    assert y==al(mu(c,x),e) and v!=al(mu(a,w),b)
    assert mi(N[c],T[e])==t and ng(al(T[v],N[w]))==mi(t,d)
    t1=mi(t,d)
    e1=mi(ng(bar[v]),t1);v1=mi(ng(bar[e]),t1)
    assert e1==al(b,d) and v1==al(y,d) and tw[w]==a and tw[c]==x
    j0=(a*q+b)*q+x;j1=(c*q+e)*q+x;j2=(c*q+e)*q+w
    assert P[j1] and not(P[j0] or P[j2]) and len({j0,j1,j2})==3
    P[j0]=P[j2]=1;keys.add((a,b,t));center_hits[c,e]+=1
    if ring:
     i=2*(a*q+b);j=2*(c*q+e);k=2*(x*q+y);l=2*(w*q+v)
     A1=(*A[i:i+2],*A[j:j+2]);B1=(*B[k:k+2],*B[l:l+2])
     key=(a,b,t)
     if key not in cache:
      cache[key]=[nmul(signed(X,A1),signed(Y,B1)) for X,Y,W in F]
     R=[nmul(signed(X,A1),signed(Y,B1)) for X,Y,W in S[:3]]+list(central[c,e])+cache[key]
     outs[j0]=signed([g[2][0]for g in S+F],R)
     outs[j2]=signed([g[2][2]for g in S+F],R)
  assert len(keys)==banks and sum(P)==q**3
  assert all(center_hits[c,e]==c for c,e in product(range(q),repeat=2))
  if ring:
   assert len(cache)==banks and len(central)==q*q and len(outs)==q**3
   for a,b,x in product(range(q),repeat=3):
    i=2*(a*q+b);y=al(mu(a,x),b);j=2*(x*q+y)
    O=signed((1,1),(nmul(A[i],B[j]),nmul(A[i+1],B[j+1])))
    assert O==outs[(a*q+b)*q+x]
 return dict(q=q,subfield_size=r,quotient_incidence_checks=q*q,
  physical_output_partition_checks=q**3 if full else 0,
  noncommutative_output_checks=q**3 if ring else 0,
  paths=q*np,center_banks=q*q,terminal_banks=banks,products=total,
  certified_asymptotic_bound_formula=cap,old_packed_products=old,
  old_packed_minus_new=old-total,terminal_cost_profile=dict(Counter(map(len,dists))))

def main():
 import sys
 assert finite()
 O=[]
 for n in map(int,sys.argv[1:] or [2,4,6]):
  u=replay(n);O.append(u);print(u,flush=True)
 (HERE/'HERMITIAN-DUAL-BANKS-EXACT-REPLAY.json').write_text(json.dumps(
  dict(local_ordered_coefficient_checks=48,fixtures=O),indent=2)+'\n')
if __name__=='__main__':main()
