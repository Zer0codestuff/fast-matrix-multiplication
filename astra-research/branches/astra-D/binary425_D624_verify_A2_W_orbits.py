from pathlib import Path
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
def mask(a,b):
 return (1<<a)|(1<<b)|(1<<(a^b))
def members(V):
 S={0}
 for v in V:S.update({x^v for x in S})
 return S
B=[(a,b)for a in range(1,32)for b in range(a+1,32)if b<(a^b)]
I={mask(a,b):i for i,(a,b)in enumerate(B)};assert len(I)==155
C={}
for l in Path('binary425-D614-clean13-A2-unmarked-representatives.log').read_text().splitlines():
 i=int(l.split()[1]);m=list(map(int,l.split()[3:]));V=list(zip(m[::2],m[1::2]))
 Q=[dy(a,b)for a,b in V];s=members(Q);assert len(s)==2048
 a=sum(dy(x,y) in s for x in range(1,8) for y in range(1,32))
 C[i]=(l,V,Q,a)
G={i:list(range(155))for i in C}
def root(F,x):
 while F[x]!=x:x=F[x]
 return x
def unite(F,x,y):
 x=root(F,x);y=root(F,y);F[max(x,y)]=min(x,y)
ans={};maps=0
for l in Path('binary425-D624-A2-W-orbits.log').read_text().splitlines():
 if l.startswith('AUTO '):
  i,*f=map(int,re.findall(r'\d+',l));assert i in C and i not in ans and len(f)==8
  A,B0=f[:3],f[3:];assert rank(A)==3 and rank(B0)==5
  l,V,Q,_=C[i];R=[dy(gl(a,A),gl(b,B0))for a,b in V];assert rank(R)==rank(Q+R)==11
  F=G[i]
  for k,(a,b)in enumerate(B):unite(F,k,I[mask(gl(a,B0),gl(b,B0))])
  maps+=1
 if l.startswith('PLAN '):
  raw=l.split(' ; ')[0].split();i,*V=map(int,raw[1:]);assert i in C and i not in ans
  assert V==[j for j in range(155)if root(G[i],j)==j]
  ans[i]=V
assert len(ans)==len(C)==377 and sum(map(len,ans.values()))==53133
order=sorted(C,key=lambda i:(C[i][3],len(ans[i]),i))
Path('binary425-D624-A2-W-orbit-plan-verified.txt').write_text(''.join(f'{i} '+(' '.join(map(str,ans[i])))+'\n' for i in order))
Path('binary425-D624-A2-reps-smaller-first.log').write_text(''.join(C[i][0]+'\n' for i in order))
print(dict(physical_projected=377,explicit_autos=maps,W_orbits=sum(map(len,ans.values())),uncompressed=377*155,Catalogue_min=C[order[0]][3],first=order[:8]))
