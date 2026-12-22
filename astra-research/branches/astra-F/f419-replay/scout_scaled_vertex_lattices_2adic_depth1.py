from collections import Counter
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
import math,json,numpy as np
P=Path(__file__).parent
D=P.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
Z=json.loads(D.read_text())['slot_factors']
def inv(A):
    n=len(A);B=[[Fraction(x)for x in r]+[int(i==j)for j in range(n)]for i,r in enumerate(A)]
    for j in range(n):
        k=next(i for i in range(j,n)if B[i][j]);B[j],B[k]=B[k],B[j];z=B[j][j];B[j]=[x/z for x in B[j]]
        for k in range(n):
            if k!=j:
                z=B[k][j];B[k]=[x-z*y for x,y in zip(B[k],B[j])]
    return [r[n:]for r in B]
def all_lat():
  n=4;L=[]
  for d in range(1,5):
    for piv in combinations(range(n),d):
       free=[j for j in range(n)if j not in piv]
       places=[(i,j)for i,k in enumerate(piv)for j in free if j>k]
       for B in product((0,1),repeat=len(places)):
          M=[[int(j==k)for j in range(n)]for k in piv]
          for x,(i,j)in zip(B,places):M[i][j]=x
          A=[r.copy()for r in M]+[[2*int(i==j)for j in range(n)]for i in free]
          A=list(map(list,zip(*A)))
          I=[[2*t for t in r]for r in inv(A)]
          assert all(t.denominator==1 for r in I for t in r)
          L.append((M,A,[[int(x)for x in r]for r in I]))
  assert len(L)==66
  return L
L=all_lat()
P0=np.array([A for _,A,_ in L],dtype=np.int64)
II=np.array([I for _,_,I in L],dtype=np.int64)
def prod(a):
 q=Fraction(1)
 for z in a:q*=z
 return q
def val(leg,U):
    x=[]
    for e,c in leg:
        t=sum(v*prod(z**h for z,h in zip(U,k))for k,v in c)
        u=prod((U[i//2]-(i%2))**q for i,q in enumerate(e))
        x.append(t/u)
    den=max(x.denominator for x in x)
    assert den&(den-1)==0
    return np.array([int(a*den)for a in x],dtype=np.int64).reshape(4,4),den.bit_length()-1
def v2(Q):
    X=np.abs(Q);X&=-X
    F=np.frexp(X)[1]-1
    return np.where(X,F,80).min(axis=(-1,-2))
def pairs(q):
    U=tuple(map(Fraction,q))
    ZT=[[val(v,U)for v in z]for z in Z]
    R=[]
    for a in range(3):
        A=np.array([m[a][0]for m in ZT])
        e=np.array([m[a][1]for m in ZT])
        C=II[:,None,None,:,:] @ A[None,None,:,:,:] @ P0[None,:,None,:,:]
        R.append(v2(C)-1-e)
    return R
grand=(49,9999);best=None;O={}
for x,y,z in product((-1,2,Fraction(1,2)),(-2,-1,1,2,Fraction(1,2),Fraction(-1,2)),(-1,2,Fraction(1,2))):
    A,B,C=pairs((x,y,z));b=(49,9999);flag=None
    for i in range(66):
        S=A[i,:,None,:]+B+C[None,:,i,:]
        cc=np.count_nonzero(S<0,axis=2);dd=np.maximum(-S,0).sum(axis=2)
        ix=np.argmin(cc*1000+dd)
        j,k=divmod(int(ix),66)
        r=(int(cc[j,k]),int(dd[j,k]))
        if r<b:b=r;flag=(i,j,k,S[j,k].tolist())
    O[str((x,y,z))]=[b,flag[:3]]
    if b<grand:
        grand=b;best=(tuple(map(str,(x,y,z))),b,flag,[L[i][:2]for i in flag[:3]])
        print('best',best[:3],flush=True)
out={'lattices_per_vertex':66,'triples_per_evaluation':66**3,'evaluations':O,'best':best}
(P/'rank48_depth1_lattice_scout.json').write_text(json.dumps(out,indent=2)+'\n')

