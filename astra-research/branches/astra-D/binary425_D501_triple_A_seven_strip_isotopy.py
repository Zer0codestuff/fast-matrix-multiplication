import re,json
from itertools import combinations
def dy(a,b):return sum(b<<(5*i)for i in range(4)if a>>i&1)
def rank(X):
 z={}
 for v in X:
  while v:
   k=v.bit_length()-1
   if k in z:v^=z[k]
   else:z[k]=v;break
 return z
def red(x,z):
 for k in sorted(z,reverse=True):
  if x>>k&1:x^=z[k]
 return x
def catalogue(text):
 g=list(map(int,re.search(r'ghost (\d+) (\d+) (\d+)',text).groups()))
 L=[tuple(map(int,re.findall(r'\d+',x)))for x in re.findall(r'\([^)]*\)',text.split(' BASIS ')[1].split(' HIGH ')[0])]
 P=rank([*(dy(1,v)for v in g),*(dy(a<<1,b)^dy(1,c)for a,b,c in L)])
 C={a:frozenset(b for b in range(1,32)if not red(dy(a,b),P))for a in range(1,16)}
 E=sum(1 for a,u in combinations(range(1,16),2)if a^u>u for b in C[a]for v in C[u]if b^v in C[a^u])
 return C,E
G=[]
for b in range(2,16):
 for c in range(1,16):
  if c in {1,b,1^b}:continue
  for d in range(1,16):
   A=(1,b,c,d);P=[0]*16
   for a in range(1,16):P[a]=P[a&(a-1)]^A[(a&-a).bit_length()-1]
   if len(set(P))==16:G.append(P)
assert len(G)==1344
def compatible(C,D,g):
 P={}
 for a in range(1,16):
  if len(C[a])!=len(D[g[a]]):return False
  if len(C[a])!=1:continue
  b=next(iter(C[a]));v=next(iter(D[g[a]]))
  while b:
   j=b.bit_length()-1
   if j not in P:P[j]=(b,v);break
   b^=P[j][0];v^=P[j][1]
  else:
   if v:return False
 r=len(P)
 if len(rank(x[1]for x in P.values()))<r:return False
 free=[j for j in range(5)if j not in P]
 def finish():
  def app(b):
   v=0
   while b:
    i=b.bit_length()-1;x,y=P[i];b^=x;v^=y
   return v
  return all(frozenset(app(b)for b in C[a])==D[g[a]]for a in range(1,16))
 def ext(k):
  if k==len(free):return finish()
  T=rank(v for b,v in P.values())
  j=free[k]
  for y in range(1,32):
   if not red(y,T):continue
   P[j]=(1<<j,y)
   if ext(k+1):return True
  del P[j]
  return False
 return ext(0)
R=[];cnt=[]
for s in open('binary425-D477-all-triple-fibre-lifts.log'):
 if not s.startswith('CLEAN7_FIBRE3 '):continue
 C,n=catalogue(s)
 if n<10:continue
 for j,(D,text) in enumerate(R):
  if any(compatible(C,D,g)for g in G):
   cnt[j]+=1;break
 else:R.append((C,s));cnt.append(1)
print('absolute exhaustive on the 144 ten-line-capable strips:',len(R),'orbits',cnt)
open('binary425-D501-triple-A-ten-line-isotopy-representatives.log','w').write(''.join(s for C,s in R))
