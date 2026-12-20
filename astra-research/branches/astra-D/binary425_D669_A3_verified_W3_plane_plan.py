from pathlib import Path
from itertools import combinations
import re
def rank(V):
 R={}
 for x in V:
  while x:
   k=x.bit_length()-1
   if k not in R:R[k]=x;break
   x^=R[k]
 return len(R)
def gl(x,G):
 z=0
 for i,c in enumerate(G):
  if x>>i&1:z^=c
 return z
def dy(a,b):
 return sum(b<<(5*i) for i in range(3) if a>>i&1)
def mask(a,b,c):
 return sum(1<<x for x in [a,b,c,a^b,a^c,b^c,a^b^c])
M=sorted({mask(a,b,c)for a,b,c in combinations(range(1,32),3)if c!=a^b})
assert len(M)==155
I={m:j for j,m in enumerate(M)}
C={}
for l in Path('binary425-D614-clean13-A2-unmarked-representatives.log').read_text().splitlines():
 i=int(l.split()[1]);m=list(map(int,l.split()[3:]));V=list(zip(m[::2],m[1::2]))
 Q=[dy(a,b)for a,b in V];assert rank(Q)==11
 C[i]=(l,V,Q)
G={i:list(range(155))for i in C}
def root(F,x):
 while F[x]!=x:x=F[x]
 return x
def unite(F,x,y):
 x=root(F,x);y=root(F,y);F[max(x,y)]=min(x,y)
maps=0
for l in Path('binary425-D624-A2-W-orbits.log').read_text().splitlines():
 if not l.startswith('AUTO '):continue
 i,*f=map(int,re.findall(r'\d+',l));assert i in C and len(f)==8
 A,B=f[:3],f[3:];assert rank(A)==3 and rank(B)==5
 l,V,Q=C[i];R=[dy(gl(a,A),gl(b,B))for a,b in V];assert rank(R)==rank(Q+R)==11
 F=G[i]
 for j,m in enumerate(M):
  k=sum(1<<gl(x,B) for x in range(1,32)if m>>x&1)
  unite(F,j,I[k])
 maps+=1
ans={i:[j for j in range(155)if root(F,j)==j]for i,F in G.items()}
order=[int(l.split()[1])for l in Path('binary425-D624-A2-reps-smaller-first.log').read_text().splitlines()]
assert len(order)==len(ans)==377
Path('binary425-D669-A3-W3-plan.txt').write_text(''.join(f'{i} '+(' '.join(map(str,ans[i])))+'\n' for i in order))
print(dict(explicit_physical_projected_maps=maps,projected_charts=len(C),W3_orbits=sum(map(len,ans.values())),uncompressed=377*155))
