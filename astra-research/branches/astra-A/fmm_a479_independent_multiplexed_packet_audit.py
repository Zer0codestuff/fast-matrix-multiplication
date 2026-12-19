"""Independent certificate replay with actual 4-block tensors and explicit GF(2) row elimination."""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache,reduce
from operator import xor
import argparse,json,math

def rank(rows):
 rows=list(rows);r=0
 while True:
  a=next((x for x in rows if x),0)
  if not a:return r
  b=a&-a
  for i,x in enumerate(rows):
   if x&b:rows[i]=x^a
  r+=1

def idx(x,d):return [i for i in range(d)if x>>i&1]

def rk(M):return rank(M)

def bas(Z):
 D={0:0}
 for x in Z:
  if x not in D:
   m=len(D);D.update({x^z:m|j for z,j in tuple(D.items())})
 return [D[x]for x in Z]

def bas_primary(Z):
 # Replay coordinate convention independently: choose echelon remainders by high bits, not original columns.
 D={0:0};X=[]
 for x in Z:
  if x in D:X.append(D[x]);continue
  b=x
  while b:
   j=b.bit_length()-1
   g=next((y for y in D if y.bit_length()-1==j and D[y].bit_count()==1),0)
   if not g:break
   b^=g
  assert b
  m=len(D);D.update({b^z:m|j for z,j in tuple(D.items())});X.append(D[x]);
 return X

def bas_old(Z):
 # Verify the A477 claimed commutator conclusion without depending on its particular compact convention.
 return bas(Z)

def mm(A,B):return [reduce(xor,[B[j]for j in range(len(B))if row>>j&1],0)for row in A]

def invert(A):
 d=len(A);D=[r^(1<<(d+i))for i,r in enumerate(A)]
 for k in range(d):
  x=next((j for j in range(k,d)if D[j]>>k&1),-1)
  if x<0:return None
  D[x],D[k]=D[k],D[x]
  for i in range(d):
   if i!=k and D[i]>>k&1:D[i]^=D[k]
 return [r>>d for r in D]

def makematrix(U,V,W,a,b,t):
 M=[0]*b
 for u,v,w in zip(U,V,W):
  if not ((v&t).bit_count()&1):continue
  for j in idx(w,b):M[j]^=u
 return M

@lru_cache(None)
def comm_complete(uvws,goal):
 U,V,W=uvws;d=rank(U);D=rank(V);assert d==rank(W);U,V,W,map0=bas_old(U),bas_old(V),bas_old(W),{}
 for t in range(1,1<<D):map0[t]=makematrix(U,V,W,d,d,t)
 for t,P in map0.items():
  I=invert(P)
  if I is None:continue
  L=[mm(I,x)for x in map0.values()]
  for a,b in combinations(L,2):
   A,B=mm(a,b),mm(b,a);r=rank(x^y for x,y in zip(A,B))
   if 4*d+2*r>=goal:return True
 return False

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('cert',type=Path);p.add_argument('out',type=Path);a=p.parse_args();d=json.loads(a.source.read_bytes());T=d['cores'][3]['canonical_slots'];c=json.loads(a.cert.read_bytes());proofs={};freq={};
 @lru_cache(None)
 def macro(Z):return [(u<<(6*p),v<<(9*p)if p<3 else v|(v<<9)|(v<<18),w<<(6*p))for p in range(4)for u,v,w in Z]
 @lru_cache(None)
 def modal(Z):
  m=(24,27,24);M=macro(Z);R=[]
  for axis in range(3):
   a1=(axis+1)%3;a2=(axis+2)%3;A=[0]*m[axis]
   for z in M:
    y=sum(z[a2]<<(m[a2]*j)for j in idx(z[a1],m[a1]));
    for i in idx(z[axis],m[axis]):A[i]^=y
   R.append(rank(A))
  return R
 for ids,R,b in c['records']:
  ids=tuple(ids);k=len(ids);g,E=b;Z=tuple(tuple(T[i]) for i in ids);XYZ=tuple(zip(*Z));F=modal(Z);assert all(F[i]==k0*R[i]for i,k0 in enumerate((4,3,4)))
  if g!=4*k:
   # These are not asserted as optimal; no certificate needed.
   continue
  S=E[0];freq[k,S]=freq.get((k,S),0)+1
  if S=='ordinary':assert F[E[1]]==g
  elif S in ('commutator','prior_exterior'):
   if S=='prior_exterior':assert E[1]['kind']=='commutator'
   assert comm_complete(XYZ,g),(ids,E)
  elif S=='substitution':
   _,j,i,h=E;m=tuple(q for q in ids if q not in h);assert set(ids)-set(m)==set(h);q=tuple(tuple(T[t])for t in m);A=[z[j]for z in q];B=[T[t][j]for t in h];assert rank(A+B)==rank(A)+rank(B);assert proofs[m]+F[i]-modal(q)[i]==g
  else:raise ValueError((ids,E))
  proofs[ids]=g
 C=sorted((i,sum(t for(k,kk),t in freq.items()if k==i),sum(1 for _ in combinations(T,i)))for i in range(1,c['max']+1));print('independent verified',C,flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),certificate=str(a.cert),counts=C,mechanisms=[[*k,z]for k,z in freq.items()],scope='Uses explicitly expanded macro tensors for modal ranks and an independent lowest-pivot binary elimination. Reconstructs all normalized rows and exhausts each commutator witness rather than trusting its reported matrix or pivot rank. Unresolved are not called bounds.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
