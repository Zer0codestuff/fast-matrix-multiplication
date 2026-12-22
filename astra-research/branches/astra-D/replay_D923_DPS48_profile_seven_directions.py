#!/usr/bin/env python3
"""Independent full rational replay of the missing arc, arithmetic and tangent span."""
from pathlib import Path
from flint import fmpq,fmpq_poly,nmod_mat
from itertools import product,combinations,permutations
from collections import Counter
import hashlib,json,numpy as np
from verify_D873_DPS48_full_tangent import raw,mod,gauge
p=1009
def mr(a):return int(a.numerator)*pow(int(a.denominator),-1,p)%p
def main():
 P=Path('verify-D922-DPS48-missing-profile-arc.json')
 W=Path('verify-D887-DPS48-five-parameter-splice.json')
 K=Path('verify-D901-DPS48-core-rational-uniformization.json')
 T,ds,_=raw();base=T.reshape(48,3,4,4)
 z=json.loads(P.read_bytes());Y=np.empty((48,3,4,4),dtype=object)
 M=[[None]*3 for _ in range(48)];d=fmpq_poly([1]);R=np.zeros((48,3,4,4),np.int64)
 for A in z['factors']:
  i,a=A['slot'],A['axis'];D=fmpq_poly(list(map(fmpq,A['den'])))
  M[i][a]=D;d=d*D//d.gcd(D)
  for k,L in enumerate(A['num']):
   N=fmpq_poly(list(map(fmpq,L)));Y[i,a].flat[k]=N
   assert N[0]/D[0]==int(base[i,a].flat[k])
   R[i,a].flat[k]=mr((N[1]*D[0]-N[0]*D[1])/(D[0]*D[0]))
 F=np.empty_like(Y)
 for i,a in product(range(48),range(3)):
  D=d//M[i][a]
  for k,h in enumerate(Y[i,a].flat):F[i,a].flat[k]=D*h
 V=F.reshape(48,3,16)
 T0=np.einsum('ti,tj,tk->ijk',*base.reshape(48,3,16).transpose(1,0,2));d3=d**3
 for a,b,c in product(range(16),repeat=3):
  assert sum(V[i,0,a]*V[i,1,b]*V[i,2,c]for i in range(48))==int(T0[a,b,c])*d3
 def Dtor(Q):
  s=Q.shape[0]
  def mult(P):
   g1=1
   for i in range(s):g1*=Q[i,P[i]]
   return g1
  return sum((-1)**sum(v[i]>v[j]for i,j in combinations(range(s),2))*mult(v)for v in permutations(range(s)))
 count=0
 for i,a in product(range(48),range(3)):
  m=2+(i>=32)
  for j in combinations(range(4),m):
   for k in combinations(range(4),m):
    assert not Dtor(Y[i,a][np.ix_(j,k)]);count+=1
 def tr(i,j,k):
  return sum(np.diag(F[i,0]@F[j,1]@F[k,2]))
 # A mixed trace product carries overall physical-leg scale (1·4·4)^2
 A=np.zeros((16,16),np.int64);d6=d**6
 for i,j in combinations(range(32,48),2):
  u=tr(i,i,j)*tr(j,j,i)
  if u==64*d6:A[i-32,j-32]=A[j-32,i-32]=1
 dd=sorted(int(v)for v in np.sum(A,axis=1));assert dd==[8]*16
 # Exhibit bipartition from neighbors and crossing matches.
 l=[i for i in range(16)if not A[0,i]];r=[i for i in range(16)if A[0,i]]
 assert len(l)==len(r)==8 and all(A[i,j]for i,j in product(l,r)) and not any(A[i,j]for i,j in combinations(l,2)) and not any(A[i,j]for i,j in combinations(r,2))
 # Replay seven tangent directions in normalized integer common leg scales.
 A0=json.loads(W.read_bytes());RR=np.zeros((5,48,3,4,4),np.int64);u=0
 rk=A0['channels_per_slot'];starts=np.cumsum([0]+rk)[:-1]
 def vert(a,key):
  d={}
  for k,L in A0['local_vertex_tapes'][a][key]:
   X=np.zeros(256,np.int64)
   for i,c in L:X[i]=c
   d[tuple(k)]=X.reshape(64,4)
  return d
 for a in range(3):
  b=(a-1)%3;v=(a+1)%3;va=A0['local_vertex_tapes'][a]['scale']
  L=vert(a,'L_channels');H=vert(a,'R_channels')
  P=vert(b,'L_channels')[0,0];Q0=vert(v,'R_channels')[0,0]
  for k in ([(1,0)] if a==1 else [(1,0),(0,1)]):
   den=dict((tuple(i),c)for i,c in A0['denominators'][a]).get(k,0)
   LL=L.get(k,np.zeros((64,4),np.int64))-L[0,0]*den
   RR0=H.get(k,np.zeros((64,4),np.int64))-H[0,0]*den
   for i,j in enumerate(rk):
    I=slice(starts[i],starts[i]+j)
    RR[u,i,a]=LL[I].T@Q0[I]%p*(ds[a]*pow(va*A0['local_vertex_tapes'][v]['scale'],-1,p))%p
    RR[u,i,b]=P[I].T@RR0[I]%p*(ds[b]*pow(va*A0['local_vertex_tapes'][b]['scale'],-1,p))%p
   u+=1
 J=np.zeros((48,3,4,4),np.int64)
 for A in json.loads(K.read_bytes())['factors']:
  i,a=A['slot'],A['axis'];D=fmpq_poly(list(map(fmpq,A['denominator'])))
  for k,L in enumerate(A['numerators']):
   N=fmpq_poly(list(map(fmpq,L)));J[i,a].flat[k]=mr((N[1]*D[0]-N[0]*D[1])/(D[0]*D[0]))
 GG=gauge(T);M=np.vstack((GG,RR.reshape(5,2304),J.reshape(1,2304),R.reshape(1,2304)))
 rank=mod(M%p,p).rank()
 assert rank==148
 doc=dict(arc_sha=hashlib.sha256(Path('verify-D922-DPS48-missing-profile-arc.json').read_bytes()).hexdigest(),five_parameter_sha=hashlib.sha256(W.read_bytes()).hexdigest(),
   core_arc_sha=hashlib.sha256(K.read_bytes()).hexdigest(),exact_brent_polynomials=4096,exact_rank_minor_polynomials=count,
   tested_brent_degree_bound=d.degree()*3,prime=p,inclusive_tangent_rank=rank,physical_gauge_rank=141,
   residual_rank_profile_directions=7,whole_atom_value='1/4',obstruction_bipartition=[[32+j for j in l],[32+j for j in r]])
 st=json.dumps(doc,indent=2)+'\n';Path('replay-D923-DPS48-seven-directions-and-K8-8.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),doc)
if __name__=='__main__':main()
