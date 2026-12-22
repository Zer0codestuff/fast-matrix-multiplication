from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
import json
p=Path(__file__).parent
D=json.loads((p/'scout_F436_balanced_diagonal.json').read_text())
D=[z for z in D if z['r']==[1,1,1]]
assert len(D)==19
P=1000003
def trim(a):
 a=list(a)
 while a and not a[-1]:a.pop()
 return tuple(a)
def add(a,b,z=1):return trim(((a[i]if i<len(a)else 0)+z*(b[i]if i<len(b)else 0))%P for i in range(max(len(a),len(b))))
def mul(a,b):
 if not a or not b:return ()
 q=[0]*(len(a)+len(b)-1)
 for i,u in enumerate(a):
  for j,v in enumerate(b):q[i+j]=(q[i+j]+u*v)%P
 return trim(q)
def div(a,b):
 s=[0]*max(0,len(a)-len(b)+1);i=pow(b[-1],-1,P)
 while len(a)>=len(b):
  j=len(a)-len(b);v=a[-1]*i%P;s[j]=v
  a=add(a,[0]*j+[x*v%P for x in b],-1)
 return trim(s),a
def ev(v,x):
 z=0
 for u in reversed(v):z=(z*x+u)%P
 return z
def rat(X,Y):
 if not any(Y):return [-1,0]
 F=();M=(1,)
 for x,y in zip(X,Y):
  c=(y-ev(F,x))*pow(ev(M,x),-1,P)%P;F=add(F,tuple(c*t%P for t in M));M=mul(M,((-x)%P,1))
 d0,d1=(),(1,);r0,r1=M,F;cand=[]
 while r1:
  if all(ev(d1,x)%P and ev(d1,x)*y%P==ev(r1,x)for x,y in zip(X,Y)):cand.append([len(r1)-1,len(d1)-1])
  q,r=div(r0,r1);r0,r1=r1,r;d0,d1=d1,add(d0,mul(q,d1),-1)
 assert cand
 return min(cand,key=sum)
out=[]
for i in range(17):
 A=[]
 for j in range(3):
  B=[]
  for k in range(16):
   V=[Q(a['W'][i][j][k])for a in D]
   B.append(rat([a['u']for a in D],[v.numerator*pow(v.denominator,-1,P)%P for v in V]))
  A.append(B)
 out.append(A)
print(Counter(tuple(v)for t in out for a in t for v in a))
(p/'scout_F436_diagonal_modular_degree.json').write_text(json.dumps(out)+'\n')
