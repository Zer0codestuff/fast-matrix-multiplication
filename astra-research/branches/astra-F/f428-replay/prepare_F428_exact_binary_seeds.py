from pathlib import Path
from itertools import product
from random import Random
from collections import Counter
import json,numpy as np
p=Path(__file__).parent
D=json.loads((p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json').read_text())['slot_factors']
J=json.loads((p.parent/'f421-replay'/'residual16_binary_exact_projection.json').read_text())
T=J['projected_tensor_row_bits'];A0=J['physical_coordinate_slices']
A=np.load(p.parent/'alphatensor_factorizations_f2.npz')['4,4,4']%2
assert A.shape==(3,16,47)
R=Random(428)
def xor(L):
 z=0
 for u in L:z^=u
 return z
def b(A):
 return xor(int(x&1)<<j for j,x in enumerate(A))
def rank(A):
 D={}
 for u in A:
  while u:
   k=u.bit_length()-1
   if k in D:u^=D[k]
   else:D[k]=u;break
 return len(D)
def inv(M):
 n=len(M)
 D=[v|1<<(i+n) for i,v in enumerate(M)]
 for j in range(n):
  t=next(i for i in range(j,n)if D[i]>>j&1);D[t],D[j]=D[j],D[t]
  for i in range(n):
   if i!=j and D[i]>>j&1:D[i]^=D[j]
 assert all(v&((1<<n)-1)==1<<i for i,v in enumerate(D))
 return [u>>n for u in D]
def tr(M,n):
 return [xor((v>>j&1)<<i for i,v in enumerate(M))for j in range(n)]
def matrix_dyads(S):
 R0=list(range(8));R.shuffle(R0)
 E={};V=[]
 for j in R0:
  x=S[j]
  while x:
   k=x.bit_length()-1
   if k in E:x^=E[k][0]
   else:E[k]=(x,len(V));V.append(x);break
 Z=[0]*len(V)
 for i,x in enumerate(S):
  while x:
   k=x.bit_length()-1;y,j=E[k];x^=y;Z[j]|=1<<i
 assert all(Z)
 return list(zip(Z,V))
def perm(T):
 q=[0,0,0]
 for i,j in enumerate(T[0]):q[j]=T[1][i]
 return tuple(q)
def verify(S):
 X=[[0]*8 for _ in range(8)]
 for a,c,d in S:
  for i in range(8):
   if a>>i&1:
    for j in range(8):
     if c>>j&1:X[i][j]^=d
 return X==T
def red(S):
 C=Counter(s for s in S if all(s))
 Q=[s for s,n in C.items()if n%2]
 while True:
  ss={}
  for i,t in enumerate(Q):
   for j in range(3):
    K=(j,tuple(t[z]for z in range(3)if z!=j))
    if K in ss:
     r=ss[K];Q[r]=tuple(a^b if k==j else a for k,(a,b)in enumerate(zip(Q[r],t)));Q.pop(i)
     break
    ss[K]=i
   else:continue
   break
  else:return sorted(t for t in Q if all(t))
# Cyclic target orientation: determine output transpose on full 16-cube.
Y=np.einsum('ir,jr,kr->ijk',*A)%2
V=np.zeros((16,16,16),dtype=int)
for i,j,k in product(range(4),repeat=3):V[4*i+j,4*j+k,4*k+i]=1
if not np.array_equal(Y,V):
 o=[4*j+i for i,j in product(range(4),repeat=2)]
 A[2]=A[2,o,:];Y=np.einsum('ir,jr,kr->ijk',*A)%2
assert np.array_equal(Y,V)
Ex=[tuple(b([sum(v for q,v in z[a][i][1])%2 for i in A0[a]])for a in range(3))for z in D[:32]]
F=[tuple(b(A[a,A0[a],i])for a in range(3))for i in range(47)]+Ex
best=[];dictP=set()
def save(S):
 S=red(S)
 if len(S)>36:return
 key=tuple(S)
 if key in dictP:return
 assert verify(S)
 best.append(S);dictP.add(key)
save(F)
K=json.loads((p.parent/'f427-replay/verify_F427_saturated_three_slice_exact_rank.json').read_text())
for a in range(3):
 M=[[0]*8 for _ in range(8)]
 for i,j,k in product(range(8),repeat=3):
  v=(i,j,k);M[v[a]][v[(a+1)%3]]|=((T[i][j]>>k)&1)<<v[(a+2)%3]
 S=[[xor(M[i][j]for i in range(8)if x>>i&1)for j in range(8)]for x in range(256)]
 L=[u for u in range(1,256)if rank(S[u])==4]
 for it in range(1500):
  P=[];H=None
  if it%3:
   O=[z for z in K if z['axis']==a and z.get('rank10_terms')]
   if O:
    H=R.choice(O);P=H['restriction'][:]
  Q=L[:];R.shuffle(Q)
  for u in Q:
   if rank(P+[u])>len(P):P.append(u)
   if len(P)==8:break
  if len(P)<8:continue
  C=tr(inv(P),8)
  Z=[]
  s=0
  if H:
   s=3
   for x,y,z in H['rank10_terms']:Z.append(perm(((a,(a+1)%3,(a+2)%3),(xor(C[i]for i in range(3)if x>>i&1),y,z))))
  for x,i in zip(C[s:],P[s:]):
   for y,z in matrix_dyads(S[i]):Z.append(perm(((a,(a+1)%3,(a+2)%3),(x,y,z))))
  save(Z)
best.sort(key=lambda t:len(t))
out=best[:400]
(p/'F428_binary_residual_seeds.in').write_text(''.join(f'{len(z)}\n'+''.join(' '.join(map(str,t))+'\n'for t in z)for z in out))
print('exact seed counts',Counter(map(len,best)),len(out),flush=True)
