"""Independent finite replay using explicit sets of XOR sums, no row elimination."""
from itertools import combinations
def run(ext):
 A=set(range(5,16))|({ext}if ext else set())
 F=[tuple(sorted((a,b,a^b)))for a,b in combinations(sorted(A),2)if a^b in A and b<a^b]
 ties=[]
 if ext==1:
  F.remove((1,6,7));ties=[(1<<1)^(1<<6),(1<<1)^(1<<7)]
 count=[0,0,0,0]
 for LL in combinations(F,9):
  count[0]+=1
  S={0}
  for q in ties+[sum(1<<a for a in line) for line in LL]:
   S.update({x^q for x in S})
  if len(S)>1<<(len(A)-5):count[1]+=1;continue
  for f in range(1,16):
   X=sum(1<<a for a in range(5,16)if (a&f).bit_count()%2)
   Y=sum((s&~X)==0 for s in S);assert Y.bit_count()==1
   if X.bit_count()-(Y.bit_length()-1)<5:
    count[2]+=1;break
  else:count[3]+=1
 return count
for ext in (0,1,4):print(ext,run(ext))
