#!/usr/bin/env python3
"""Independent audit of tape expansions, physical bank keys and noncommutation."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
L=((-1,1,1,0),(-1,0,1,0),(1,-1,-1,-1),(0,0,1,0),(0,0,0,1),(0,1,0,0),(1,-1,0,0))
R=((0,1,1,-1),(-1,-1,-1,1),(0,1,0,-1),(1,0,0,0),(0,1,0,0),(0,0,1,-1),(0,0,1,0))
def words(ts):return {f'{"abcd"[i]}{"uvwx"[j]}':s for i,j in product(range(4),repeat=2) if (s:=sum(L[t][i]*R[t][j] for t in ts))}
w1,w2=words([0,1]),words([0,2])
assert w1=={'au':1,'bv':1,'bw':1,'bx':-1,'cu':-1}
assert w2=={'cw':1,'dx':1,'dv':-1,'aw':-1,'bw':1}
def setup(p,F):
 h=len(F);q=p**h;r=p**(h//2)
 def seq(v):return [v//p**j%p for j in range(h)]
 def enc(v):return sum(p**j*(x%p) for j,x in enumerate(v))
 D=list(map(seq,range(q)))
 A=[[enc([x+y for x,y in zip(u,v)]) for v in D]for u in D];N=[L.index(0) for L in A]
 M=[]
 for u in D:
  row=[]
  for v in D:
   S=[0]*(2*h-1)
   for i,x in enumerate(u):
    for j,y in enumerate(v):S[i+j]+=x*y
   for i in range(2*h-2,h-1,-1):
    for j,x in enumerate(F):S[i-h+j]-=x*S[i]
   row.append(enc(S[:h]))
  M.append(row)
 assert all(sorted(M[x])==list(range(q)) for x in range(1,q))
 def pow0(x,k):
  a=1
  while k:
   if k%2:a=M[a][x]
   x=M[x][x];k//=2
  return a
 bar=[pow0(x,r) for x in range(q)]
 norm=[M[x][bar[x]] for x in range(q)]
 return q,r,A,N,M,bar,norm
def ringmod(ch):
 def add(coeffs,v):return tuple(sum(s*t[i] for s,t in zip(coeffs,v))%ch for i in range(4))
 def mul(X,Y):return tuple(sum(X[2*i+k]*Y[2*k+j] for k in range(2))%ch for i,j in product(range(2),repeat=2))
 assert mul((0,1,0,0),(0,0,1,0))!=mul((0,0,1,0),(0,1,0,0))
 return add,mul
def run(p,F):
 q,r,A,N,M,bar,D=setup(p,F)
 z=[N[bar[i]] for i in range(q)]
 bankC={};bankH={};Cpaths=Counter();Hpaths=Counter();examples={}
 ringtests={2:0,4:0};out={}
 for c,e in product(range(q),repeat=2):
  x=z[c];y=A[M[c][x]][e]
  bankC[c,e]=(c,e,x,y);out[(c,e,x)]=1
 npath=0
 for a,c in product(range(q),repeat=2):
  if a>=c:continue
  x,w=z[c],z[a]
  d=D[A[a][N[c]]]
  assert d and a!=c and w!=x
  for b in range(q):
   y=A[M[a][x]][b];e=A[y][D[x]]
   v=A[M[c][w]][e]
   assert y==A[M[c][x]][e] and v==A[A[b][N[D[a]]]][d]
   assert A[v][N[A[M[a][w]][b]]]==d
   C=(c,e);H=(a,b,d)
   center=(c,e,x,y);terminal=(a,b,w,v)
   assert C in bankC and bankC[C]==center
   if H not in bankH:bankH[H]=terminal
   else:assert bankH[H]==terminal
   Cpaths[C]+=1;Hpaths[H]+=1
   assert (a,b,x) not in out and (c,e,w) not in out
   out[(a,b,x)]=out[(c,e,w)]=1
   npath+=1
   # Direct numerical checks in two noncommutative rings of even characteristic.
   if q<=25 and (a+b+c)%5==0:
    for ch in ringtests:
     add,mul=ringmod(ch)
     def val(kind,i,j,t):
      import random
      R0=random.Random(63289+kind*1993+i*6721+j*7472+t*1683)
      return tuple(R0.randrange(ch) for _ in range(4))
     X=[val(0,i,j,t) for i,j in [(a,b),(c,e)] for t in (0,1)]
     Y=[val(1,i,j,t) for i,j in [(x,y),(w,v)] for t in (0,1)]
     P=[mul(add(l,X),add(r,Y)) for l,r in zip(L,R)]
     assert add((1,1,1,-1),[P[t] for t in (0,1,3,5)])==add((1,1),[mul(X[0],Y[0]),mul(X[1],Y[1])])
     assert add((1,1),[P[t] for t in (3,4)])==add((1,1),[mul(X[2],Y[0]),mul(X[3],Y[1])])
     assert add((1,1,1,1),[P[t] for t in (0,2,4,6)])==add((1,1),[mul(X[2],Y[2]),mul(X[3],Y[3])])
     ringtests[ch]+=1
 assert set(bankC.values()).isdisjoint(bankH.values())
 assert len(set(bankH.values()))==len(bankH)
 assert all(Cpaths[c,e]==c for c,e in bankC)
 assert len(out)==q**3 and len(bankC)==q*q
 assert len(bankH)<=q*(q-1)*(r-1)
 # Counterexamples to discarding the center intercept or the terminal distance in a bank.
 assert len({c for c,e in bankC})<len(bankC)
 short=Counter((a,b) for a,b,d in bankH)
 ex=next((k for k,t in short.items() if t>1),None)
 if ex:examples['same_leaf_different_terminal_distances']=[(d,bankH[(*ex,d)][3]) for a,b,d in bankH if (a,b)==ex]
 return {'q':q,'path_count':npath,'checked_outputs':len(out),'center_banks':len(bankC),'terminal_banks':len(bankH),
         'ordered_ring_paths':ringtests,'wrong_key_falsification':examples,
         'number_of_products_for_this_label_order':3*npath+2*len(bankC)+2*len(bankH)}
fixtures=[(2,[1,1]),(3,[1,0]),(2,[1,1,0,0]),(5,[2,0]),(7,[1,0]),(3,[2,1,0,0])]
R0=[run(*v) for v in fixtures]
(Path(__file__).parent/'hermitian_two_banks_only_result.json').write_text(json.dumps({'word_expansions':[w1,w2],'fixtures':R0},indent=2)+'\n')
print(json.dumps(R0,separators=(',',':')))
