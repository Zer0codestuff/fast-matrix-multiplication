#!/usr/bin/env python3
"""Independent serialized core readback, transversality, and 2-adic oracle."""
from pathlib import Path
from itertools import product,combinations,permutations
import hashlib,json,numpy as np
from flint import fmpq,fmpq_poly,nmod_mat
from verify_D873_DPS48_full_tangent import raw

def main():
 P=Path('verify-D901-DPS48-core-rational-uniformization.json');z=json.loads(P.read_bytes())
 J=Path('verify-D893-DPS48-nonintegral-atom-orbit.json');j=json.loads(J.read_bytes())
 A,sc,B=raw();Brent=B[32*48:].astype(np.int64)
 Q=np.empty((48,3,4,4),dtype=object)
 M={};p=1009;der=np.zeros(768,np.int64);base=A[32:].reshape(16,3,4,4)
 for L in z['factors']:
  i,a=L['slot'],L['axis'];D=fmpq_poly(list(map(fmpq,L['denominator'])))
  M[i,a]=D
  for k,v in enumerate(L['numerators']):
   V=fmpq_poly(list(map(fmpq,v)));Q[i,a].flat[k]=V
   assert V[0]/D[0]==int(base[i-32,a].flat[k])
   d=(V[1]*D[0]-V[0]*D[1])/(D[0]*D[0])
   der[48*(i-32)+a*16+k]=int(d.numerator)*pow(int(d.denominator),-1,p)%p
 MM=Q[32:].reshape(16,3,16)
 gh=[M[i,0]*M[i,1]*M[i,2]for i in range(32,48)]
 D=gh[0];assert all(d==D for d in gh)
 T=np.einsum('ti,tj,tk->ijk',*base.reshape(16,3,16).transpose(1,0,2))
 for a,b,c in product(range(16),repeat=3):
  assert sum(MM[i,0,a]*MM[i,1,b]*MM[i,2,c]for i in range(16))==int(T[a,b,c])*D
 E=[]
 for i,a in product(range(16),range(3)):
  MM0=base[i,a]
  for R in combinations(range(4),3):
   for S in combinations(range(4),3):
    K0=Q[i+32,a][np.ix_(R,S)]
    def det(X):
      return sum((-1)**sum(v[k]>v[l]for k,l in combinations(range(3),2))*X[0,v[0]]*X[1,v[1]]*X[2,v[2]]for v in permutations(range(3)))
    assert not det(K0)
    H=np.zeros((16,3,4,4),np.int64)
    F=MM0[np.ix_(R,S)]
    for h,l in product(range(3),repeat=2):
     W=np.delete(np.delete(F,h,0),l,1);H[i,a,R[h],S[l]]=(-1)**(h+l)*(W[0,0]*W[1,1]-W[0,1]*W[1,0])
    E.append(H.reshape(-1))
 J0=np.column_stack([Brent,np.array(E).T])%p
 def mod(X):return nmod_mat(*X.shape,(X%p).reshape(-1).tolist(),p)
 assert mod(J0).rank()==735 and not np.any(der@J0%p)
 G=[]
 for i,a in product(range(16),range(2)):
  Y=np.zeros((16,3,4,4),np.int64);Y[i,a]=base[i,a];Y[i,2]=-base[i,2]
  G.append(Y.reshape(-1))
 assert mod(np.stack(G)).rank()==32 and mod(np.vstack([G,der])).rank()==33
 def tr(a,b,c):
  return sum(np.diag(Q[a,0]@Q[b,1]@Q[c,2])),M[a,0]*M[b,1]*M[c,2]*sc[0]*sc[1]*sc[2]
 def ft(a,b,k):
  X=[a]*3;Y=[b]*3;X[k]=b;Y[k]=a
  u,v=tr(*X);r,s=tr(*Y)
  return u*r,v*s
 u,v=ft(32,37,2);x,y=ft(32,41,2)
 assert 2*(u*y+x*v)==v*y
 I=tuple(range(48));Omega={(I,0):[]};todo=[(I,0)]
 P0=[tuple(json.loads(Path(s[0]).read_bytes())['term_permutation']) for s in j['axis_reflection_generators']]
 K=sorted(set(range(32,48)))
 for g,a in todo:
  for i,h in enumerate(P0):
   k=(tuple(h[j] for j in g),a^1)
   if k not in Omega:Omega[k]=Omega[(g,a)]+[i];todo.append(k)
 S={}
 for (g,a),v in Omega.items():S.setdefault(tuple(sorted([g[i]for i in (32,37,41)])),v)
 assert len(S)==64
 hit_min=8;false_witness=[]
 for X in combinations(K,7):
  if all(set(X)&set(s)for s in S):false_witness.append(X)
 assert not false_witness
 doc=dict(core_arc_sha=hashlib.sha256(P.read_bytes()).hexdigest(),
   checks=dict(Brent=4096,rank_minors=len(E),ambient_variables=768,rank_mod_prime=p,Jacobian_rank=735,
              independent_slot_gauges=32,rank_including_arc_direction=33),
   exact_arithmetic="f(32,37;W)+f(32,41;W)=1/2",
   lower_non2integral_atoms=8,orbit_edges=[(s,g)for s,g in sorted(S.items())],checked_seven_vertex_covers=11440)
 st=json.dumps(doc,indent=2)+'\n';Path('verify-D902-DPS48-core-germ-and-arithmetic.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),{k:v for k,v in doc.items()if k!='orbit_edges'})
if __name__=='__main__':main()
