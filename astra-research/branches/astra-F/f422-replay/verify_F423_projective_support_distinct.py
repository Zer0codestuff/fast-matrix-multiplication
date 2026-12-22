from pathlib import Path
from itertools import combinations
from collections import Counter
import os,json
root=Path(__file__).parent
P=root/'doublecaps'
def dot(x,y):return (x&y).bit_count()%2
def omask(b):return sum(1<<t for t in range(1,256) if not any(dot(t,h)for h in b))
def rank(A):
 X={}
 while A:
  z=A&-A;A^=z;q=z.bit_length()-1
  while q:
   j=q.bit_length()-1
   if j in X:q^=X[j]
   else:X[j]=q;break
 return len(X)
def full():
 for d in (3,4,5,6,7):
  p=P/f'{"cap" if d==3 else "recursive"}_axis0_d{d}.txt'
  for l in p.read_text().splitlines():
   c,*b=map(int,l.split())
   yield c,b
D=[(c,omask(b))for c,b in full()if c<=3]
FULL=(1<<256)-2
low=[0]*256
for c,w in D:
 if c>1:continue
 for u in range(1,256):
  if w>>u&1:low[u]=1
rep={}
for u in range(1,256):
 if low[u]:continue
 w=0
 for c,W in D:
  if c<=2 and W>>u&1:w|=W
 reps=FULL&~w|(1<<u)
 rep[u]=(reps.bit_count(),rank(reps))
assert set(rep)=={3,4,119,120,128,136} and set(rep.values())=={(33,6)}
print('repeat test',rep)
from time import monotonic
now=monotonic()
M={}
for u in range(1,256):
 for v in range(u+1,256):
  w=u^v
  if w>v:
   Q=(1<<u)|(1<<v)|(1<<w)
   M[Q]=FULL
for c,W in D:
 Y=[]
 while W:
  z=W&-W;W^=z;Y.append(z.bit_length()-1)
 Q=sum(1<<x for x in Y)
 for u,v in combinations(Y,2):
  w=u^v
  if w>v and (Q>>w)&1:
   L=(1<<u)|(1<<v)|(1<<w)
   if c<3:M[L]=0
   else:M[L]&=~Q
hist=Counter()
last={}
for q,w in M.items():
 if not w:hist['excluded capacity']+=1
 else:
  W=w|q
  rr=rank(W)
  hist[str(rr)]+=1
  if rr==8:last[str(q)]=[t for t in range(1,256)if W>>t&1]
assert hist==Counter({'excluded capacity':10635,'8':160})
print('line test',hist,'secs',monotonic()-now)
(root/'scout_F422_binary_lines.json').write_text(json.dumps({'repeat_test':rep,'line_test':hist,'capacity_survivors':last},indent=2)+'\n')
