#!/usr/bin/env python3
"""Global hypotheses for the trace-graph coercivity lemma on two DPS arcs."""
from pathlib import Path
from flint import fmpq,fmpq_poly,fmpz_poly,nmod_mat
from collections import Counter
import json,hashlib,numpy as np
from itertools import product,combinations
from math import lcm
from verify_D858_fixed_output_dps_arc import det
from verify_D873_DPS48_full_tangent import mod
def main():
 P=[Path('verify-D901-DPS48-core-rational-uniformization.json'),
    Path('verify-D922-DPS48-missing-profile-arc.json')]
 p=1009;Z0=[]
 for J in P:
  z=json.loads(J.read_bytes());Q=np.empty((48,3,4,4),dtype=object);D={};P0=fmpq_poly([1]);Q0=[fmpq_poly([1])for a in range(3)]
  for L in z['factors']:
   i,a=L['slot'],L['axis'];D[i,a]=fmpq_poly(list(map(fmpq,L.get('den',L.get('denominator')))));P0=P0*D[i,a]//P0.gcd(D[i,a])
   Q0[a]=Q0[a]*D[i,a]//Q0[a].gcd(D[i,a])
   for k,v in enumerate(L.get('num',L.get('numerators'))):Q[i,a].flat[k]=fmpq_poly(list(map(fmpq,v)))
  P1=P0.numer()
  def tr(A):
   i,j,k=A;return sum(np.diag(Q[i,0]@Q[j,1]@Q[k,2]))
  def strip(f):
   if not f:return f
   g=f.gcd(P1)
   while g.degree()>0:
    f=f//g;g=f.gcd(P1)
   return f
  out={}
  for i in range(32,48):
   L=tr((i,i,i));assert L==D[i,0]*D[i,1]*D[i,2]*32
  all_edges=[];eqs=[]
  for a in range(3):
   S=[]
   for i,j in combinations(range(32,48),2):
    k=[i]*3;l=[j]*3;k[a]=j;l[a]=i
    f=tr(k);g=tr(l)
    if f and g and strip((f*g).numer()).degree()==0:
     S.append([i,j]);x=np.zeros((16,3),np.int64);x[i-32,a]=1;x[j-32,a]=-1;eqs.append(list(x.flat))
   all_edges.append(S)
  for i in range(16):
   A=np.zeros((16,3),np.int64);A[i]=1;eqs.append(list(A.flat))
  Z=np.array(eqs,np.int64);assert mod(Z,p).rank()==46
  G=np.empty((16,3,4,4),object)
  for a in range(3):
   T=[]
   for i in range(32,48):
    c=Q0[a]//D[i,a];T.extend([c*f for f in Q[i,a].flat])
   d=lcm(*(int(f.denom())for f in T))
   for j,f in enumerate(T):G[:,a,:,:].flat[j]=(d*f).numer()
  inv=[]
  for a in range(3):
   B=G[:,a];r=fmpz_poly();W=[]
   for i,j in combinations(range(16),2):
    m=(B[i]+B[j]).tolist();d=det(m)
    if not d:continue
    q=strip(d);s=r.gcd(q)
    if r!=s:W.append((i+32,j+32));r=s
    if r.degree()==0:break
   inv.append(dict(mode=a,pairs=W,remaining=[int(v)for v in r.coeffs()]))
   print(J.name,'invertible',a,W,r.degree(),flush=True)
  W=[]
  for i,j in product(range(16),repeat=2):
   W.append((G[i,0]@G[j,1]).reshape(-1).tolist())
  g=fmpz_poly();w=[]
  for t in (0,-2,2,3,-3,5,-5,7,9,13,19,23,41):
   if not P1(t):continue
   D0=np.array([[int(v(t))%p for v in x]for x in W],np.int64).T
   R,n=mod(D0%p,p).rref()
   if n<16:continue
   I=[next(i for i in range(256)if R[k,i])for k in range(16)]
   d=det([W[i]for i in I]);assert d and int(d(t))%p
   q=strip(d);v=g.gcd(q)
   if v!=g:
    g=v;w.append([t,I]);print('products',J.name,t,g.degree(),flush=True)
   if g.degree()==0:break
  O=dict(source_sha=hashlib.sha256(J.read_bytes()).hexdigest(),self_trace_core=2,trace_unit_graphs=all_edges,
         row_rank_mod1009=46,regular_invertibility=inv,regular_UV_product_span=dict(samples=w,remaining=[int(v)for v in g.coeffs()]))
  Z0.append(O)
 st=json.dumps(Z0,indent=2)+'\n';Path('replay-D929-DPS48-regular-core-coercivity.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
