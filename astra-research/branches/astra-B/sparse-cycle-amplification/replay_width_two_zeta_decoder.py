"""Replays transpose-AND-convolution decoder on all 256 types in M2(Z)."""
from itertools import product
from random import Random
from pathlib import Path
import json
from replay_multi_diagonal import evaluate,ngadd,ngneg
from replay_reciprocal_orbit import nmul

def butterflies(F,L,sign):
 V=list(F)
 for j in range(L):
  for t in range(1<<L):
   if t>>j&1:
    U=V[t^(1<<j)]
    V[t]=ngadd(V[t],U if sign>0 else ngneg(U))
 return V

def decor(F,C,L):
 U=butterflies(F,L,-1)
 for t in range(1<<L):
  a=sum(not(t&c)for c in C)
  assert a and not a&(a-1)
  for _ in range(a.bit_length()-1):U[t]=ngadd(U[t],U[t])
 return butterflies(U,L,1)

def run():
 L=8;N=1<<L
 C=(0,0b00001111,0b11110000,0b11111111)
 S={t for t in range(N)if any(not(t&c)for c in C[1:])}
 R=Random(882)
 A,B=[[tuple(tuple(R.randint(-4,4)for _ in range(4))for t in range(2))
        for _ in range(N)]for _ in range(2)]
 zero=(0,)*4
 cache={}
 for a,s in product(range(N),S):
  u,v=A[a];w,x=B[a^s]
  cache[a,a^s]=(nmul(ngadd(u,ngneg(v)),w),nmul(u,ngadd(w,x)))
 F0=[decor([cache[a,a^s][0]if s in S else zero for s in range(N)],C,L)for a in range(N)]
 F1=[decor([cache[b^s,b][1]if s in S else zero for s in range(N)],C,L)for b in range(N)]
 for F,sign in ((F0,0),(F1,1)):
  for a,t in product(range(N),repeat=2):
   direct=[]
   for c in C:
    s=t&~c
    ix=(a,a^s)if sign==0 else (a^s,a)
    direct.append(cache[ix][sign]if s in S else zero)
   assert F[a][t]==ngadd(zero,*direct)
 got=set();priv=0
 for t in range(N):
  if t in S:continue
  H=tuple(c&t for c in C);assert len(set(H))==len(C)
  used=set()
  for a in range(N):
   if a in used:continue
   U=[a^h for h in H];used.update(U)
   AA=[A[x]for x in U];BB=[B[x^t]for x in U]
   av=ngadd(zero,*(x[0]for x in AA));bv=ngadd(zero,*(x[0]for x in BB))
   p0=nmul(av,bv);priv+=1
   for i,x in enumerate(U):
    y=x^t
    assert (x,y)not in got;got.add((x,y))
    aq=ngadd(av,ngneg(AA[i][0]),AA[i][1]);bq=ngadd(bv,ngneg(BB[i][0]),ngneg(BB[i][1]))
    z=ngadd(p0,ngneg(nmul(aq,bq)),ngneg(F0[x][t]),ngneg(F1[y][t]));priv+=1
    assert z==ngadd(nmul(AA[i][0],BB[i][0]),nmul(AA[i][1],BB[i][1]))
 for a,t in product(range(N),S):
  b=a^t;assert (a,b)not in got;got.add((a,b))
 assert len(got)==N*N
 print(dict(N=N,bank_types=len(S),matched_outputs=N*(N-len(S)),classical_outputs=N*len(S),
            total_target_coordinates=len(got),independent_adjoints=2*N*N,private=priv,
            ring='M2(Z)'))
if __name__=='__main__':run()
