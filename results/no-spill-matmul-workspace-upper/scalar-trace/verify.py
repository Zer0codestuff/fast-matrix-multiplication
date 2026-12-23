import itertools as I, json
from fractions import Fraction as F
def prod(a,b):return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2)) for i in range(2) for j in range(2))
U=[(1,0,0,1),(0,0,1,1),(1,0,0,0),(0,0,0,1),(1,1,0,0),(-1,0,1,0),(0,1,0,-1)]
V=[(1,0,0,1),(1,0,0,0),(0,1,0,-1),(-1,0,1,0),(0,0,0,1),(1,1,0,0),(0,0,1,1)]
M=[(1,0,0,1),(0,0,1,-1),(0,1,0,1),(1,0,1,0),(-1,1,0,0),(0,0,0,1),(1,0,0,0)]
Z=[(m[0],m[2],m[1],m[3]) for m in M]
banks=(U,V,Z)
def digits(x,t,base):
 return tuple((x//base**i)%base for i in range(t-1,-1,-1))
def rows(e):
 b=2**e
 for rs in I.product(range(7),repeat=e):
  sets=[]
  for bank in banks:
   ss=[]
   for i in range(b):
    for j in range(b):
     z=1
     for digit,l,r in zip(rs,digits(i,e,2),digits(j,e,2)):
      z*=bank[digit][2*l+r]
     if z:ss.append((i,j,z))
   sets.append(ss)
  yield sets
def expand_triplet(triple,e,h,scaleadd,zero):
 n=h*2**e
 for ts in rows(e):
  args=[]
  for links,bank in zip(ts,triple):
   buf=[zero]*(h*h)
   for i,j,z in links:
    for x in range(h):
     for y in range(h):
      w=x*h+y
      buf[w]=scaleadd(buf[w],z,bank[(i*h+x)*n+j*h+y])
   args.append(buf)
  yield tuple(args)
def add(a,z,b):return tuple(x+z*y for x,y in zip(a,b))
def direct(a,b,c,n,zero,mul,sadd):
 ans=zero
 for i,j,k in I.product(range(n),repeat=3):
  ans=sadd(ans,1,mul(mul(a[i*n+j],b[j*n+k]),c[k*n+i]))
 return ans
def stage(args,e,h,zero,mul,sadd):
 ans=zero
 for sub in expand_triplet(args,e,h,sadd,zero):
  ans=sadd(ans,1,direct(*sub,h,zero,mul,sadd))
 return ans
brent=0
for e in (1,2):
 n=2**e; s=n*n
 tally=[0]*(s**3)
 for u,v,w in rows(e):
  for (i,j,a),(k,l,b),(m,q,c) in I.product(u,v,w):
   tally[((i*n+j)*s+k*n+l)*s+m*n+q]+=a*b*c
 for i,j,k,l,m,q in I.product(range(n),repeat=6):
  assert tally[((i*n+j)*s+k*n+l)*s+m*n+q]==int(j==k and l==m and q==i)
  brent+=1
fixtures=0
zero=(0,0,0,0)
for t in range(1,4):
 n=2**t
 for seed in range(3):
  tri=tuple(tuple(tuple((3*i+7*j+5*k+11*seed)%13-6 for k in range(4)) for i in range(n*n)) for j in range(3))
  ref=direct(*tri,n,zero,prod,add)
  for e in range(t+1):
   assert stage(tri,e,2**(t-e),zero,prod,add)==ref
   fixtures+=1
assert F(4)/F(9,4)==F(16,9)
mu=F(16,9)
assert 3-mu/2+mu**2/16-F(9,4)==F(19,324)
assert (F(1,2)-F(27,64))*16==F(5,4)
ledger=0
for a,b,c in I.product(range(1,15),repeat=3):
 x,y,z=sorted((F(a),F(b),F(c)),reverse=True); G=x+y
 w=G+max(0,G*z-x*y)**2/(4*x*y*z)
 theta=1-G/w
 assert G+theta*w==w and (1-theta)*G==G**2/w
 ledger+=1
print(json.dumps(dict(brent_coefficients=brent,noncommuting_block_schedules=fixtures,shape_ledgers=ledger),sort_keys=True))
