#!/usr/bin/env python3
"""Finite base action on the seven-dimensional full rank-profile tangent."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from collections import Counter
import hashlib,json,numpy as np
from flint import nmod_mat
from verify_D873_DPS48_full_tangent import raw,mod,gauge
p=1009
def rat(s):
 q=Q(s);return q.numerator*pow(q.denominator,-1,p)%p
def inv(a):return np.array(list(map(int,mod(a%p,p).inv().entries()))).reshape(4,4)
def trace(A):return sum(int(A[i,i])for i in range(A.shape[0]))%p
def jets():
 T,ds,_=raw();G=gauge(T)
 R,n=mod(G%p,p).rref();G=np.array(list(map(int,R.entries())),np.int64).reshape(144,2304)[:n];assert n==141
 J=json.loads(Path('verify-D873-DPS48-full-tangent.json').read_text());K=json.loads(Path('scout-D885-DPS48-profile-second-order.json').read_text())
 X=np.zeros((10,2304),np.int64)
 for i,L in enumerate(J['tangent_basis']):
  for j,v in L:X[i,j]=v
 Y=np.array(K['kernel'],np.int64).T@X%p
 return T,ds,G,Y
def main():
 P=Path('scout-D899-DPS48-full-core-symmetry.json');z=json.loads(P.read_bytes())
 D=sorted(Path('.').glob('scout-D882-DPS48-axis-reflection-*json'))
 T,ds,G,Y=jets();T=T.reshape(48,3,4,4);W=np.vstack([G,Y]);Q0,n=mod(W%p,p).rref()
 assert n==148
 piv=[next(k for k in range(W.shape[1])if Q0[i,k])for i in range(n)]
 O=mod(W[:,piv],p).inv()
 Y=Y.reshape(7,48,3,4,4)
 def get(f):
  A=json.loads(f.read_bytes());g=np.array([[rat(x)for x in m]for m in A['physical_gauges']]).reshape(3,4,4)
  q=A['term_permutation'];rr=np.array([[rat(x)for x in R]for R in A['atom_factor_ratios']])
  return g,q,rr
 H,h,r0=get(D[0]);s=[1,0,2]
 group=[];hpos=[]
 for i,f in enumerate(D):
  F,q,r1=get(f)
  for odd in (False,True):
   Q=[F[a]@inv(H[(s[a]+1)%3]).T%p for a in range(3)] if not odd else F
   rr=np.array([r0[i,s]*r1[h[i]]%p for i in range(48)]) if not odd else r1
   pp=[q[h[i]]for i in range(48)] if not odd else q
   src=s if odd else [0,1,2]
   A=[inv(Q[(a+1)%3])for a in range(3)]
   V=np.zeros_like(Y)
   for a in range(3):
    K=Y[:,:,src[a]]
    if odd:K=K.transpose(0,1,3,2)
    B=[int(ds[a])*pow(int(ds[src[a]]*r[a]),-1,p)%p for r in rr]
    V[:,pp,a]=Q[a]@K@A[a]*np.array(B).reshape(1,-1,1,1)%p
   M=mod(V.reshape(7,2304)[:,piv],p)*O
   P1=np.array(list(map(int,M.entries())),np.int64).reshape(7,148)
   assert not np.any((P1@W-V.reshape(7,2304))%p)
   Q1=P1[:,141:]
   is_pos=next((x for x in z['subgroup_matrices'] if x['reflect']==odd and x['permutation']==[q-32 for q in pp[32:]]),None) is not None
   group.append(dict(label=f.name,odd=odd,core_tangent_positive=is_pos,modular_profile_action=Q1.tolist()))
   if is_pos:hpos.append(Q1)
 print('character full on 64',Counter(trace(np.array(A['modular_profile_action'])) for A in group))
 for h in ([g for g in group if not g['odd']],group,[g for g in group if g['core_tangent_positive']]):
  R=np.vstack([np.array(g['modular_profile_action'])-np.eye(7,dtype=np.int64)for g in h])
  print('fix',len(h),7-mod(R%p,p).rank())
 O0=Counter()
 for a in group:
  R=np.array(a['modular_profile_action'])
  O0[(a['odd'],trace(R),mod((R-np.eye(7,dtype=np.int64))%p,p).rank())]+=1
 print('element types',O0)
 S=dict(prime=p,full_essential_profile_tangent=7,verified_repr_members=len(group),orbit=group)
 st=json.dumps(S,indent=2)+'\n';Path('scout-D913-DPS48-profile-symmetry-tangent.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest())
if __name__=='__main__':main()
