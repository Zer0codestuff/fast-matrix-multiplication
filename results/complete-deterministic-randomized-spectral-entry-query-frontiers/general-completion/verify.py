import json, random
from fractions import Fraction as F
from math import ceil
rng=random.Random(492117)
cph=cr=ck=ct=0
for n in (64,96,128,256,1024,4096,16384,32768,65536,131072):
 for d in (8,16,32,64):
  e=F(1,d)
  if e*e*n<1: continue
  r=ceil(16*e*e*n)
  qmax=F(1,65536)*min(n*n,n/e**4)
  assert r<=17*e*e*n and r<=F(17,64)*n
  assert F(17,64)<F(5,8)**2
  assert F(5,8)+F(17,256)<1
  assert 4*(1-F(1,65536))>2
  for _ in range(1 if n>=131072 else (5 if n>=16384 else 20)):
   q=int(qmax)*3//4 if n>=131072 else min(n*n, int(qmax)*rng.randrange(1,100)//100)
   # explicit physical positions; repeat independent irregular masks
   pairs={(i%n,(i//n+i)%n) for i in range(q)} if n>=131072 else {(rng.randrange(n),rng.randrange(n)) for i in range(q)}
   deg=[0]*n
   for i,j in pairs:deg[i]+=1
   T=set(sorted(range(n),key=lambda i:(deg[i],i))[:r])
   M={(i,j) for i,j in pairs if i in T}
   h=len(M)
   assert h*n<=r*len(pairs)
   assert (r*n-h)**2>4*e*e*n*n*r*n
   assert r*r*len(pairs)*65536<=17**2*n**3
   assert all((i,j) in M for i,j in pairs if i in T)
   cph+=len(M);cr+=1
# Exact scalar tent kernel with magnitudes: F(log z)=min(z,1/z)
for a in [F(i,17) for i in range(36)]:
 for b in [F(i,19) for i in range(39)]:
  for L in (F(1,8),F(1,2),F(1),F(2)):
   v=a*b
   w=min(v,L*L/v) if v else F(0)
   assert 0<=w<=v and (v==w if v<=L else v-w<=v*v/L)
   ck+=1
# actual rational unit vectors using 3-4-5 rotations
for x in ((F(3,5),F(4,5)),(F(0),F(1)),(F(5,13),F(12,13))):
 for y in ((F(3,5),F(4,5)),(F(0),F(1)),(F(5,13),F(12,13))):
  for L in (F(1,100),F(1,8),F(1,2),F(1),F(2)):
   v=[abs(a*b) for a in x for b in y]
   assert sum(t*t for t in v)==1
   assert sum(t-min(t,L*L/t) for t in v if t)>=0
   assert sum(t-min(t,L*L/t) for t in v if t)<=1/L
   ct+=1
for n in (1,7,64,1000):
 for e in (F(1,8),F(1,16),F(1,100)):
  L=4/(e*n);delta=e*e/48
  for norm in (F(0),F(n,3),F(n),F(5*n),F(n*n)):
   assert 2/L+L*delta*n*(2*norm+n)<=F(3,4)*e*max(n,norm)
# Actual signed 2x2 rational orthogonal transformations and physical
# Schur products: verify L² I -(E∘B)^T(E∘B) PSD by exact principal minors.
cschur=0
units=((F(3,5),F(4,5)),(F(0),F(1)),(F(5,13),F(12,13)),(F(-12,13),F(5,13)))
for a,b in units:
 for sign in (-1,1):
  E=((a,-sign*b),(b,sign*a))
  for x in units:
   for y in units:
    for L in (F(1,100),F(1,10),F(1,2),F(1),F(2)):
     B=[]
     for i in range(2):
      row=[]
      for j in range(2):
       v=x[i]*y[j]
       w=(1 if v>=0 else -1)*min(abs(v),L*L/abs(v)) if v else F(0)
       row.append(E[i][j]*w)
      B.append(row)
     H=[[L*L*(i==j)-sum(B[k][i]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
     assert H[0][0]>=0 and H[1][1]>=0 and H[0][0]*H[1][1]>=H[0][1]**2
     cschur+=1
assert cph>0
print(json.dumps(dict(binary_cases=cr,actual_mask_entries=cph,kernel_cells=ck,outer_tail_cases=ct,physical_schur_psd=cschur),sort_keys=True))
