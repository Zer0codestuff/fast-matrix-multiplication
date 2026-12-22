"""Finite exact marked tape vertex automorphism check; stdlib until conjugacy."""
from pathlib import Path
from itertools import product, permutations
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
import json
p=Path(__file__).parent
pin="312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7"
s=(p.parent.parent/"astra-D"/"verify-D1069-DPS48-independent-vertex-integral-laurent.json").read_bytes()
assert sha256(s).hexdigest()==pin
C=(-1,-2,-1,-2,-1,-2)
S=[[[Q(sum(v*(-1)**sum(g) for g,v in z),prod(x**n for x,n in zip(C,e))) for e,z in l]for l in u]for u in json.loads(s)["slot_factors"]]
n=32
ij=list(product(range(4),repeat=2))
def mm(x,y):return [sum(x[4*i+k]*y[4*k+j]for k in range(4))for i,j in ij]
def tp(x):return [x[4*j+i]for i,j in ij]
def tr(x):return sum(x[i*5]for i in range(4))
def dot(x,y):return sum(x[4*i+j]*y[4*j+i]for i,j in ij)
T=[[mm(mm(x[a],x[(a+1)%3]),x[(a+2)%3])for x in S[:n]]for a in range(3)]
assert all(tr(x)==1 and mm(x,x)==x for t in T for x in t)
A=[[tuple(dot(t[i],t[j])for t in T)for j in range(n)]for i in range(n)]
def counters(A):
 return [tuple(sorted(Counter(u).items())) for u in A]
def scan(sigma):
 B=[[tuple(a[i]for i in sigma)for a in b]for b in A]
 C,D=counters(A),counters(B)
 I=[{j for j in range(n)if C[i]==D[j]}for i in range(n)]
 z=[-1]*n;ans=[];nodes=0
 def dfs(I):
  nonlocal nodes
  nodes+=1
  I=[(len(k),i,k)for i,k in enumerate(I)if z[i]<0]
  if not I:ans.append(z[:]);return
  _,i,L=min(I,key=lambda q:q[:2])
  for j in sorted(L):
   z[i]=j;V=[None]*n
   for _,i2,L2 in I:
    if z[i2]<0:V[i2]={j2 for j2 in L2 if j2!=j and A[i][i2]==B[j][j2]}
   dfs(V);z[i]=-1
 dfs(I)
 return nodes,ans
def conj(i,sigma,f,rev):
 from flint import fmpq as Qf, fmpq_mat as M
 def cq(q):return Q(int(q.numerator),int(q.denominator))
 def fm(z):return M(4,4,[Qf(q.numerator,q.denominator)for q in z])
 W=[]
 for j,k in enumerate(f):
  u=T[sigma[i]][k];v=T[i][j]
  if rev:u=tp(u)
  for a,b in ij:
   W.append([(u[4*d+b]if c==a else Q(0))-(v[4*a+c]if d==b else Q(0))for c,d in ij])
 P,r=M([[Qf(q.numerator,q.denominator)for q in row]for row in W]).rref()
 if r==16:return None
 assert r==15,r
 I=[next(j for j in range(16)if P[a,j])for a in range(15)];k=next(j for j in range(16)if j not in I)
 b=[Q(0)]*16;b[k]=Q(1)
 for a,j in enumerate(I):b[j]=-cq(P[a,k])
 B=fm(b)
 assert B.det()
 return b,list(map(cq,B.inv().entries()))
def atom(x):
 c=[next(t for t in a if t)for a in x]
 return (prod(c),)+tuple(tuple(q/s for q in a)for a,s in zip(x,c))
AS=list(map(atom,S))
Z=[]
for sigma in permutations(range(3)):
 nodes,ans=scan(sigma);rev=sigma[1]!=(sigma[0]+1)%3
 z=[]
 for f in ans:
  G=[conj(i,sigma,f,rev)for i in range(3)]
  if any(g is None for g in G):continue
  O=[[mm(mm(G[a][0],tp(x[sigma[(a+1)%3]]) if rev else x[sigma[a]]),G[(a+1)%3][1])for a in range(3)]for x in S]
  B=list(map(atom,O));ext=[AS[i]==B[j]for i,j in enumerate(f)]
  assert all(ext)
  k=sum((Counter(AS[32:])&Counter(B[32:])).values())
  z.append(dict(exterior_slot_permutation=f,common_core_atoms=k,full_tape=k==16))
 q=dict(vertex_permutation=sigma,nodes=nodes,pair_trace_isomorphisms=len(ans),exact_projector_conjugacies=z)
 print(sigma, nodes, len(ans),[u['common_core_atoms']for u in z],flush=True);Z.append(q)
out=p/'verify_F479_base_D1069_vertex_permutations.json'
out.write_text(json.dumps(dict(source_sha256=pin,vertices=Z),indent=2,default=str)+'\n')
print(sha256(out.read_bytes()).hexdigest())
