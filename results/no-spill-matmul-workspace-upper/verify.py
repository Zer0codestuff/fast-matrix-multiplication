import itertools as I, json
from fractions import Fraction as F
def prod(a,b):return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2)) for i in range(2) for j in range(2))
def add(a,z,b):return tuple(x+z*y for x,y in zip(a,b))
U=[(1,0,0,1),(0,0,1,1),(1,0,0,0),(0,0,0,1),(1,1,0,0),(-1,0,1,0),(0,1,0,-1)]
V=[(1,0,0,1),(1,0,0,0),(0,1,0,-1),(-1,0,1,0),(0,0,0,1),(1,1,0,0),(0,0,1,1)]
M=[(1,0,0,1),(0,0,1,-1),(0,1,0,1),(1,0,1,0),(-1,1,0,0),(0,0,0,1),(1,0,0,0)]
zero=(0,0,0,0)
def direct(A,B,m,k,n):
 C=[zero]*(m*n)
 for i,z,j in I.product(range(m),range(k),range(n)):
  C[i*n+j]=add(C[i*n+j],1,prod(A[i*k+z],B[z*n+j]))
 return C
fixtures=positions=0
for h,k,l,batch,seed in I.product(range(1,5),range(2,7),range(1,5),range(1,5),range(2)):
 if batch>=k:continue
 A=[tuple((3*i+7*j+5*z+11*seed)%13-6 for z in range(4)) for i,j in I.product(range(2*h),range(2*k))]
 B=[tuple((5*i+2*j+9*z+seed)%11-5 for z in range(4)) for i,j in I.product(range(2*k),range(2*l))]
 T=[zero]*(4*h*l)
 for v in range(7):
  C=[zero]*(h*l)
  ar=br=0
  for s in range(0,k,batch):
   q=min(batch,k-s)
   X=[zero]*(h*q);Y=[zero]*(q*l)
   for i,z in I.product(range(h),range(q)):
    for a,c in I.product(range(2),repeat=2):
     X[i*q+z]=add(X[i*q+z],U[v][a*2+c],A[(a*h+i)*2*k+c*k+s+z]);ar+=1
   for z,j in I.product(range(q),range(l)):
    for a,c in I.product(range(2),repeat=2):
     Y[z*l+j]=add(Y[z*l+j],V[v][a*2+c],B[(a*k+s+z)*2*l+c*l+j]);br+=1
   C=[add(x,1,y) for x,y in zip(C,direct(X,Y,h,q,l))]
  assert ar==4*h*k and br==4*k*l
  for a,i,c,j in I.product(range(2),range(h),range(2),range(l)):
   d=(a*h+i)*2*l+c*l+j
   T[d]=add(T[d],M[v][2*a+c],C[i*l+j])
 assert T==direct(A,B,2*h,2*k,2*l)
 fixtures+=1;positions+=len(T)
assert F(121,624)+F(13,828)==F(9025,43056)
assert 1-F(9025,43056)==F(34031,43056)>F(3,4)
ledgers=0
for p0,b0 in I.product(range(1,150),repeat=2):
 if p0>=b0:continue
 p,b=F(p0,b0),F(1);G=b+p;w=G+p**2/(4*b)
 fstar=(b-p)/G
 f=min(fstar/2,p/(8*w))
 assert f>0
 first=G+f*w
 second=G+f*p**2/(4*b)+p*(1-f)**2/(4*(1+f))
 assert max(first,second)<G+p/4
 assert G**2<=2*p*w if p*p+p**3/2>=1 else G**2>2*p*w
 if b>=F(745,624)*p:
  a=p/12;d=F(121,624)*p;c=d-a
  assert p+a<=b-c and c>=a and b-c+p-a+(p-a)**2/(4*(p+a))==G
  assert c+a+a*a/(4*c)==F(9025,43056)*p
 ledgers+=1
print(json.dumps(dict(chunked_noncommuting_schedules=fixtures,verified_output_positions=positions,rational_shape_ledgers=ledgers),sort_keys=True))
