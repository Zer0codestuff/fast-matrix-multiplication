from fractions import Fraction as F
import random,json
rng=random.Random(151522)
count=0;cells=0
def mul(A,B):
    return [[sum(x*y for x,y in zip(row,col))for col in zip(*B)]for row in A]
for n in (2,3,5,8,12):
 for h in (1,2,4,7):
  for rep in range(8):
   b=6; X=1<<b;p=n+2;mod=X**p
   widths=[rng.randrange(0,2)for _ in range(n)]
   widths[rng.randrange(n)]+=n
   A=[[rng.randrange(-(X**w),X**w)if w else 0 for w in widths]for i in range(n)]
   # Use signed magnitudes for the left digit bank; each retained pair
   # (l,i) is one short column independent of all RHS/digit positions.
   B=[[rng.randrange(mod)for c in range(h)]for i in range(n)]
   pairs=[];L=[]
   for i in range(n):
    for l in range(widths[i]+1):
     v=[(-1 if A[j][i]<0 else 1)*(abs(A[j][i])//X**l%X)for j in range(n)]
     if any(v):pairs.append((l,i));L.append(v)
   if not pairs:continue
   C=list(map(list,zip(*L)))
   D=[[B[i][c]//X**(j-l)%X if j>=l else 0 for j in range(p)for c in range(h)]for l,i in pairs]
   E=mul(C,D)
   got=[]
   for i in range(n):
    row=[]
    for c in range(h):
     carry=0;v=0
     for j in range(p):
      carry,d=divmod(carry+E[i][j*h+c],X);v+=d*X**j
     row.append(v)
    got.append(row)
   true=[[x%mod for x in row]for row in mul(A,B)]
   assert got==true
   assert len(pairs)<=sum(widths)+n
   count+=1;cells+=n*h
a=F(2371339,10**6);be=F(27,50)
R=F(92,100)*F(2794633,10**6)+F(8,100)*F(3250035,10**6)
assert max(a+1-be,R,2+be*(a-1))==F(2831339,10**6)
a=F(9,4);be=F(68,125);R=2+be+1/(4*(1+be))
assert max(a+1-be,R,2+be*(a-1))==F(2706,1000)
print(json.dumps(dict(digit_bank_controls=count,exact_modular_output_cells=cells,published_exponent="2.831339",conditional_exponent="2.706"),indent=2,sort_keys=True))
