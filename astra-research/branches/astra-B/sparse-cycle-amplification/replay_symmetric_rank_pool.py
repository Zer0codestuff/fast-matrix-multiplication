"""Independent finite explicit width-two certificates for binary label spaces."""
from itertools import product,combinations
from random import Random
from pathlib import Path
import json
from replay_multi_diagonal import exact_local,evaluate,ngadd
from replay_reciprocal_orbit import nmul

HERE=Path(__file__).parent
def small(full):
 m=3;pos=sorted(product(range(m),repeat=2) if full else ((i,j)for i in range(m)for j in range(i,m)))
 N=1<<len(pos)
 def outer(u,v):return sum(((u>>i&1)*(v>>j&1))<<k for k,(i,j) in enumerate(pos))
 S={outer(u,v)for u in range(1<<m)for v in (range(1<<m) if full else (u,))}
 if not full:assert len(S)==8
 O=sorted(S);good={}
 # Every plane is checked directly by xor, independent of the classification proof.
 for a,b,c in combinations(O,3):
  t=a^b^c
  if t not in good:good[t]=(0,t^a,t^b,t^c)
 bad=set(range(N))-set(good)
 if not full:assert bad==S
 else:
  assert not bad
 for t,V in good.items():
  assert len(set(V))==4 and set(a^b for a,b in product(V,repeat=2))==set(V)
  assert all(t^u in S for u in V[1:])
 r=Random(836);A,B=[[tuple(tuple(r.randint(-3,3)for _ in range(4))for t in range(2))
                     for _ in range(N)]for t in range(2)]
 assert nmul(A[0][0],B[0][0])!=nmul(B[0][0],A[0][0])
 cache={};seen=set();private=0;badg=0
 for a in range(N):
  for t in S:
   b=a^t;u,v=A[a];w,x=B[b]
   cache[a,b]=nmul(ngadd(u,tuple(-z for z in v)),w),nmul(u,ngadd(w,x))
 for t,V in good.items():
  U=set()
  for a in range(N):
   if a in U:continue
   R=[a^v for v in V];U.update(R)
   P=[(i,i^t)for i in R];private+=5
   assert not seen.intersection(P);seen.update(P)
   for i,j in product(range(4),repeat=2):
    if i!=j:assert (P[i][0],P[j][1]) in cache
   for (i,j),v in zip(P,evaluate(nmul,A,B,cache,P),strict=True):
    assert v==ngadd(nmul(A[i][0],B[j][0]),nmul(A[i][1],B[j][1]))
 for i,t in product(range(N),bad):
  j=i^t;assert (i,j)not in seen;(seen.add((i,j)))
  a,b=A[i];u,v=B[j]
  assert t in S
  assert ngadd(cache[i,j][0],nmul(b,ngadd(u,v)))==ngadd(nmul(a,u),nmul(b,v))
  badg+=1
 assert len(seen)==N*N and len(cache)==N*len(S)
 r=private+2*len(cache)+badg;old=(3*N*N+N+1)//2
 return dict(full_binary_3x3_labels=full,n=N,local_tape_coefficients=exact_local(4),
  bank_types=len(S),good_types=len(good),bad_types=len(bad),noncommutative_outputs=len(seen),
  private=private,bank_pairs=len(cache),extra_bad=badg,products=r,hopcroft_kerr=old,savings=old-r)
def main():
 O=[small(z)for z in (False,True)]
 for x in O:print(x,flush=True)
 (HERE/'MULTI-DIAGONAL-DENSE-SYMMETRIC-RANK-POOL-REPLAY.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
