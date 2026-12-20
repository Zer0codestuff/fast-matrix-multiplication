from pathlib import Path
import re,sys
def reduce(D,x):
 while x:
  k=x.bit_length()-1
  if k not in D:return x
  x^=D[k]
 return 0
def basis(V):
 D={}
 for x in V:
  x=reduce(D,x)
  if x:D[x.bit_length()-1]=x
 return D
def dy(a,b,n=4):return sum(b<<(5*i) for i in range(n)if a>>i&1)
def parse(p,f):
 for l in Path(p).read_text().splitlines():
  if l.startswith(f):yield l
Q={}
for l in parse('binary425-D614-clean13-A2-unmarked-representatives.log','REP '):
 i=int(l.split()[1]);V=list(map(int,l.split()[3:]));Q[i]=[dy(a,b,3)for a,b in zip(V[::2],V[1::2])]
assert len(Q)==377
raw=0;R=set();H={}
for stem in sys.argv[1:]:
 for l in parse(stem,'CLEAN13 '):
  fs,m=l.split(' ATOMS ');i,w,v,n=map(int,re.findall(r'\d+',fs[len('CLEAN13 '):]));actual=set(tuple(map(int,p.split(',')))for p in m.split())
  V=[dy(a,b)for a,b in actual];L=basis(V);assert len(L)==13
  assert {(a,b)for a in range(1,16)for b in range(1,32)if not reduce(L,dy(a,b))}==actual
  assert {b for a,b in actual if a==1}=={w,v,w^v}
  assert max(sum(a==b for b,c in actual)for a in range(1,16))<=3
  assert max(sum(v==c for b,c in actual)for v in range(1,32))<=3
  W=[dy(a>>1,b,3)for a,b in actual];assert len(basis(W))==len(basis(W+Q[i]))==11
  high=[]
  for a,b in sorted(actual):
   for c,d in sorted(actual):
    if a>=c or a^c<=c or b==d:continue
    if (a^c,b^d) in actual:high.append(dy(a,d))
  assert len(high)==n and len(basis(V+high))==20
  assert n>=8 and (n>=10 or len(actual)>=15)
  K=L.copy();
  for h in sorted(K):
   for j in [j for j in K if j>h and (K[j]>>h)&1]:K[j]^=K[h]
  R.add((i,w,v,tuple(sorted(K.items()))));raw+=1;H[n]=H.get(n,0)+1
print(dict(records=raw,physical_within_mark_key=len(R),geometry_hist=H))
