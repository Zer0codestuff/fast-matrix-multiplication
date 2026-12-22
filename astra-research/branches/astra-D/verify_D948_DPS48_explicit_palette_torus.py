#!/usr/bin/env python3
"""Global nondegenerate incidence chart: four-cycle point pairs and four monomial planes."""
from pathlib import Path
import numpy as np,json,hashlib
from itertools import permutations,product
from flint import fmpq as Q, fmpq_mpoly_ctx
from audit_D876_LiWangHu_accurate_orbit_match import read

def normal(x):return tuple(q/next(v for v in x if v) for q in x)
def rays(T,cols):
 return [normal(next(v for v in X if any(v)))for X in (T.transpose(0,2,1)if cols else T)]
R=fmpq_mpoly_ctx.get(('x','y'),'lex');x,y=R.gens();q=R.constant
def model():
 _,T=read()
 P=[]
 for a in range(3):
  M,N=T[a,:32],T[(a-1)%3,:32]
  A=rays(M,True);B=rays(N,False)
  rev=(a!=0)
  U,V=(B,A)if rev else (A,B)
  assert len(set(U))==len(set(V))==8
  E={tuple(i for i,v in enumerate(u)if v)for u in U}
  cyc=next(p for p in permutations(range(4))if p[0]==0 and all(tuple(sorted([p[j],p[(j+1)%4]]))in E for j in range(4)))
  def slot(u):
   j=next(j for j in range(4)if u[cyc[j]] and u[cyc[(j+1)%4]])
   r=u[cyc[(j+1)%4]]/u[cyc[j]]
   assert r in (-1,1)
   return j,int(r==1)
  frame={tuple(int(k==i)for k in range(4)):i for i in range(4)}
  # A diagonal sign gauge may exchange the plus and minus ray on some edges.
  admiss={frozenset(o)for o in [(0,1),(1,2),(2,3),(0,3)]}
  old={frozenset(j for j in range(4)if v[cyc[j]]==-v[cyc[(j+1)%4]])for v in V if v not in frame}
  from itertools import combinations
  flip=next(frozenset(o)for k in (0,2,4)for o in combinations(range(4),k)
       if {r^frozenset(o)for r in old}==admiss)
  sign=[None]*4;sign[cyc[0]]=1
  for j in range(3):sign[cyc[j+1]]=sign[cyc[j]]*(-1 if j in flip else 1)
  assert sign[cyc[0]]==sign[cyc[3]]*(-1 if 3 in flip else 1)
  U=[normal([v*z for v,z in zip(u,sign)])for u in U]
  V=[normal([v*z for v,z in zip(u,sign)])for u in V]
  ea=[slot(u)for u in U]
  da=[]
  for v in V:
   if v in frame:
    da.append(('frame',frame[v]));continue
   j=tuple(j for j in range(4)if v[cyc[j]]==-v[cyc[(j+1)%4]])
   assert j in {(0,1),(1,2),(2,3),(0,3)}
   da.append(('dense',j))
  assert len(set(da))==8
  # Rows are rational vectors with common denominator m; clear it.
  umat={}
  for j,b in product(range(4),range(2)):
   u=[q(0)]*4;u[cyc[j]]=q(1) if j<3 else x*y
   c=[x,y,x,y][j]if b else q(1)
   u[cyc[(j+1)%4]]=-c;umat[j,b]=u
  vmat={}
  for k in range(4):vmat[('frame',k)]=[q(int(k==j))for j in range(4)]
  for o in [(0,1),(1,2),(2,3),(0,3)]:
   v=[q(0)]*4
   v[cyc[3]]=q(1)
   for j in (2,1,0):
    v[cyc[j]]=v[cyc[j+1]]*([x,y,x,y][j]if j in o else q(1))
   vmat['dense',o]=v
  for u,e,v,f in zip(U,ea,V,da):
   U0=[sum(c*(-1)**(m[0]+m[1])for m,c in p.to_dict().items())for p in umat[e]]
   V0=[sum(c*(-1)**(m[0]+m[1])for m,c in p.to_dict().items())for p in vmat[f]]
   assert normal(U0)==tuple(Q(str(q))for q in u) and normal(V0)==tuple(Q(str(q))for q in v),(a,cyc,u,e,v,f,normal(U0),normal(V0))
  for e,f in product(set(ea),set(da)):
   s=sum(i*j for i,j in zip(umat[e],vmat[f]))
   expected=(e,f)in zip(ea,da)
   assert bool(s)==expected
   if s:
    F=s
    for fac in (x,y,x-1,y-1):
     while F%fac==0:F//=fac
    assert F.total_degree()==0
  W=[]
  for e,f in zip(ea,da):
   u,v=umat[e],vmat[f]
   u=[i*z for i,z in zip(u,sign)];v=[i*z for i,z in zip(v,sign)]
   if rev:u,v=v,u
   z=sum(i*j for i,j in zip(u,v));assert z
   W.append((u,v,z))
  P.append((cyc,rev,sign,ea,da,W))
 return P
def main():
 P=model()
 out=dict(source_base='DPS accurate 48 tape',base_chart=[-1,-1],per_vertex=[
 dict(cycle=list(c),transpose=tr,physical_sign_chart=sign,sparse_label=e,dense_label=a,verified_all_pairings=64,
    nonzero_pairing_divisor_support=['x','y','x-1','y-1'],
    slot_projectors=[dict(outer_numerator=[str(u[i]*w[j])for i,j in product(range(4),repeat=2)],
       trace_denominator=str(z))for u,w,z in W])for c,tr,sign,e,a,W in P])
 st=json.dumps(out,indent=2)+'\n';f=Path('verify-D948-DPS48-explicit-palette-torus.json');f.write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),[k[0]for k in P],flush=True)
if __name__=='__main__':main()
