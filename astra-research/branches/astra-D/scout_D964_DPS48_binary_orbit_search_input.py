#!/usr/bin/env python3
from pathlib import Path
import numpy as np,json
from itertools import product
from random import Random
from flint import nmod_mat
from collections import Counter

def nm(A):return nmod_mat(*A.shape,A.reshape(-1).tolist(),2)
def ar(A):return np.array(A.tolist(),np.int64)
def main():
 P=json.loads(Path('scout-D963-DPS48-binary-exterior-symmetry.json').read_bytes())
 D=json.loads(Path('verify-D961-DPS48-universal-binary-residual.json').read_bytes())
 W=np.zeros(4096,np.int64)
 for i,v in D['full_integral_nonzero_residual']:W[i]=v
 W=W.reshape(16,16,16)%2
 C=[];B=[];S=[]
 v=np.array([[i>>k&1 for k in range(8)]for i in range(256)],np.int64)
 for a in range(3):
  J,r=nm(W.swapaxes(0,a).reshape(16,-1).T.copy()).rref();assert r==8
  Z=ar(J)[:8]
  U=(v@Z%2).reshape(256,4,4)
  C.append([next(j for j in range(16)if Z[i,j])for i in range(8)])
  B.append(U)
  S.append([i for i in range(1,256)if nm(U[i]).rank()<=2])
 K=W[np.ix_(*C)]
 assert [len(I)for I in S]==[73]*3
 H=[]
 for T in P:
  F=list(map(tuple,T['physical_gauges']));F=np.array(F,np.int64)
  I=np.array([ar(nm(g).inv())for g in F])
  axes=T['vertex_axis_permutation'];tr=T['transpose_each']
  p=[axes[(a+int(tr))%3]for a in range(3)]
  G=np.zeros((3,256),np.int64)
  for a in range(3):
   X=B[a];b=p[a]
   Y=(F[a]@X@I[(a+1)%3] if not tr else F[(a+1)%3]@X.transpose(0,2,1)@I[a])%2
   G[a]=Y.reshape(256,16)[:,C[b]]@np.array([1<<j for j in range(8)],np.int64)
   assert np.array_equal(B[b][G[a]],Y)
   assert {int(G[a,i])for i in S[a]}==set(S[b])
  U=np.zeros((8,8,8),np.int64)
  for i,j,k in np.argwhere(K):
   X=[G[0,1<<i],G[1,1<<j],G[2,1<<k]]
   Z=[None]*3
   for a in range(3):Z[p[a]]=v[int(X[a])]
   U^=np.einsum('i,j,k->ijk',*Z)
  assert np.array_equal(U,K)
  H.append((p,G))
 # Abstract group is the faithful action on the marked vertices and outer labels.
 M=[tuple(q['vertex_axis_permutation'])+tuple(q['outer_permutation'])for q in P]
 A={q:k for k,q in enumerate(M)}
 assert len(A)==1152
 ID=A[tuple(range(3))+tuple(range(32))]
 def comp(i,j):
  u,w=M[i],M[j]
  return A[tuple(u[w[a]]for a in range(3))+tuple(u[3+w[a]]for a in range(3,35))]
 def group(S,Q,maxn=128):
  X=set(S);Y=list(S)
  while Y:
   i=Y.pop()
   for g in Q:
    z=comp(i,g)
    if z not in X:
     X.add(z);Y.append(z)
     if len(X)>maxn:return None
  return tuple(sorted(X))
 # Cache all 128x128 products after finding one Sylow 2 subgroup.
 rng=Random(8279223);g0=(ID,);gs=[]
 for i in range(600):
  U=rng.randrange(1152)
  if U in g0:continue
  X=group((ID,),gs+[U],128)
  if X and len(X) in (1,2,4,8,16,32,64,128):g0=X;gs.append(U)
  if len(g0)==128:break
 assert len(g0)==128,len(g0)
 print('Sylow128',flush=True)
 V={(i,j):comp(i,j)for i,j in product(g0,repeat=2)}
 def gen(S,maxn):
  X={ID};Y=[ID]
  while Y:
   i=Y.pop()
   for g in S:
    z=V[i,g]
    if z not in X:
     X.add(z);Y.append(z)
     if len(X)>maxn:return None
  return tuple(sorted(X))
 O=[(ID,)];visited={(ID,):[]}
 for h in O:
  if len(h)>=64:continue
  hs=visited[h]
  for i in g0:
   if i in h:continue
   g=gen(hs+[i],64)
   if g and g not in visited:visited[g]=hs+[i];O.append(g)
 print('subgroup count',Counter(map(len,O)),flush=True)
 # Collapse conjugates in the whole 1152 group.
 I={i:next(j for j in range(1152)if comp(i,j)==ID)for i in range(1152)}
 Q=[]
 for n in (64,32,16,8,4,2):
  V={h for h in O if len(h)==n}
  while V:
   h=min(V)
   qs={tuple(sorted(comp(comp(i,x),I[i])for x in h))for i in range(1152)}
   V.difference_update(qs)
   g=visited[h]
   Q.append((h,g))
  print('conjugacy',n,len([x for x,y in Q if len(x)==n]),flush=True)
 f=Path('scout-D964-DPS48-binary-orbit-search-input.json')
 b=dict(case='D961',size=len(P),id=ID,allowed=S,actions=[[p,G.tolist()]for p,G in H],groups=[dict(group=h,generators=g)for h,g in Q],
    binary_target=[list(map(int,q))for q in np.argwhere(K)])
 f.write_text(json.dumps(b,separators=(',',':'))+'\n')
 print('wrote',f,flush=True)
if __name__=='__main__':main()
