from pathlib import Path
from itertools import product
from fractions import Fraction
import hashlib,json,numpy as np
P=Path(__file__).parent
D=P.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=D.read_bytes();sha=hashlib.sha256(raw).hexdigest()
assert sha=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
Z=json.loads(raw)['slot_factors'];q=(-1,-1,-1)
def prod(a):
 x=1
 for z in a:x*=z
 return x
def val(leg,U):
 x=[]
 for e,c in leg:
  t=sum(v*prod(z**h for z,h in zip(U,k))for k,v in c)
  u=prod((U[i//2]-(i%2))**q for i,q in enumerate(e))
  x.append(Fraction(t,u))
 den=max(t.denominator for t in x)
 return [int(t*den)for t in x],den
L=[[val(a,q)for a in s]for s in Z[32:]];m=max(prod(e for _,e in a)for a in L)
T=np.zeros((16,16,16),dtype=np.int64)
for s in L:T+=m//prod(e for _,e in s)*np.einsum('i,j,k->ijk',*(np.array(t,dtype=np.int64)for t,e in s))
assert np.count_nonzero(T%m)==0
T//=m
def rank_piv(A):
 A=A.copy()%2;n=A.shape[0];k=0;piv=[]
 for j in range(A.shape[1]):
    Q=np.flatnonzero(A[k:,j])
    if not len(Q):continue
    i=k+int(Q[0]);A[[i,k]]=A[[k,i]];A[k+1:]=(A[k+1:]-A[k+1:,j:j+1]*A[k:k+1])%2
    piv.append(j);k+=1
    if n==k:break
 return piv
U=[rank_piv(np.moveaxis(T,j,0).reshape(16,-1).T)for j in range(3)]
assert all(len(u)==8 for u in U)
Y=T[np.ix_(*U)]%2
assert all(len(rank_piv(np.moveaxis(Y,j,0).reshape(8,-1).T))==8 for j in range(3))
Q=[[int(sum(int(x)<<i for i,x in enumerate(r)))for r in M]for M in Y]
Z={'source_sha':sha,'t':q,'first_residual_slot':32,'physical_coordinate_slices':U,'projected_tensor_row_bits':Q,
   'claim':'All 16 rational atoms sum to exact integral tensor; coordinate restricts to binary concise 8x8x8.'}
(P/'residual16_binary_exact_projection.json').write_text(json.dumps(Z,indent=2)+'\n')
(P/'residual16_binary_exact_projection.txt').write_text('\n'.join(' '.join(map(str,A))for A in Q)+'\n')

