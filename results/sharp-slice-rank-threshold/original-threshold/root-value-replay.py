#!/usr/bin/env python3
"""Exact gcd-only value and split-base-root extraction over moving fields.
No field-width-sized arrays or enumeration of the whole field.
Prime arithmetic and binary extension bit-polynomial fields."""
import random,json,math
class Prime:
 def __init__(self,q):self.q=q;self.p=q
 def add(self,a,b):return (a+b)%self.q
 def neg(self,a):return (-a)%self.q
 def mul(self,a,b):return a*b%self.q
 def inv(self,a):return pow(a,self.q-2,self.q)
class Binary:
 def __init__(self,n,f):
  self.p=2;self.q=1<<n;self.n=n;self.f=f
  # Explicit irreducibility certificate (n=8,16 power of two).
  def gcd(a,b):
   while b:
    while a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    a,b=b,a
   return a
  x=2
  for i in range(1,n+1):
   x=self.mul(x,x)
   if i==n//2:assert gcd(x^2,f)==1
  assert x==2
 def add(self,a,b):return a^b
 def neg(self,a):return a
 def mul(self,a,b):
  y=0
  while b:
   if b&1:y^=a
   a<<=1
   if a&self.q:a^=self.f
   b>>=1
  return y
 def inv(self,a):
  b=self.q-2;y=1
  while b:
   if b&1:y=self.mul(a,y)
   a=self.mul(a,a);b>>=1
  return y
def trim(a):
 while a and not a[-1]:a.pop()
 return a
def add(F,a,b):
 d=max(len(a),len(b));return trim([F.add(a[i]if i<len(a)else 0,b[i]if i<len(b)else 0)for i in range(d)])
def neg(F,a):return [F.neg(x)for x in a]
def sub(F,a,b):return add(F,a,neg(F,b))
def mul(F,a,b):
 if not a or not b:return []
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]=F.add(c[i+j],F.mul(x,y))
 return trim(c)
def divrem(F,a,b):
 a=a[:];b=b[:];assert b;out=[0]*max(0,len(a)-len(b)+1);iv=F.inv(b[-1])
 while len(a)>=len(b):
  i=len(a)-len(b);c=F.mul(a[-1],iv);out[i]=c
  for j,y in enumerate(b):a[i+j]=F.add(a[i+j],F.neg(F.mul(c,y)))
  a=trim(a)
 return trim(out),a
def mod(F,a,b):return divrem(F,a,b)[1]
def gcd(F,a,b):
 while b:a,b=b,mod(F,a,b)
 if not a:return a
 iv=F.inv(a[-1]);return [F.mul(iv,x)for x in a]
def powmod(F,a,n,f):
 x=[1];a=mod(F,a,f)
 while n:
  if n&1:x=mod(F,mul(F,x,a),f)
  a=mod(F,mul(F,a,a),f);n>>=1
 return x
def basegcd(F,f):return gcd(F,f,sub(F,powmod(F,[0,1],F.q,f),[0,1])) if len(f)>1 else[1]
def split(F,f,rng,S):
 assert f[-1]==1
 if len(f)==1:return []
 if len(f)==2:return [F.neg(f[0])]
 d=len(f)-1
 for _ in range(4096):
  h=trim([rng.randrange(F.q)for _ in range(d)]);S['split_attempts']+=1
  if F.p!=2:z=sub(F,powmod(F,h,(F.q-1)//2,f),[1])
  else:
   z=[];y=h
   for _ in range(F.n):
    z=add(F,z,y);y=mod(F,mul(F,y,y),f)
  g=gcd(F,f,z)
  if 1<len(g)<len(f):
   k,r=divrem(F,f,g);assert not r
   S['proper_splits']+=1
   return split(F,g,rng,S)+split(F,k,rng,S)
 raise Exception('fixed replay cap')
def rootpoly(F,roots):
 f=[1]
 for a in roots:f=mul(F,f,[F.neg(a),1])
 return f
def main():
 rng=random.Random(130490)
 for F in [Prime(65537),Prime(104729),Prime(998244353),Binary(8,0x11b),Binary(16,0x1100b)]:
  S={'q':F.q,'split_attempts':0,'proper_splits':0,'verified_roots':0,'rank_values':0,'gcds':0}
  for case in range(40):
   # known distinct roots, random exponents nested across companion invariant factors
   roots=rng.sample(range(F.q),rng.randint(1,12));groups=rng.randint(1,5)
   badquad=[]
   # generate an irreducible quadratic using gcd x^q−x instead of field enumeration
   while True:
    f=[rng.randrange(F.q),rng.randrange(F.q),1]
    if len(basegcd(F,f))==1:badquad=f;break
   mult=[0]*len(roots);h=einf=0;meta=[];fs=[];ivs=[]
   for _ in range(groups):
    mult=[v+rng.randint(0,2)for v in mult];h+=rng.randint(0,1);einf+=rng.randint(0,2)
    f=rootpoly(F,[a for a,m in zip(roots,mult)for _ in range(m)])
    for _ in range(h):f=mul(F,f,badquad)
    fs.append(f);ivs.append(einf);meta.append((list(mult),h,einf))
   g=sum(len(f)-1+e for f,e in zip(fs,ivs));D=g;bad=0
   for f,e,(mu,h,ee) in zip(fs,ivs,meta):
    want=sorted(a for a,m in zip(roots,mu)if m)
    gcdpoly=basegcd(F,f);S['gcds']+=1
    assert len(gcdpoly)-1==len(want)
    actual=sorted(split(F,gcdpoly,rng,S));assert actual==want
    assert rootpoly(F,actual)==gcdpoly
    S['verified_roots']+=len(actual)
    D-=len(gcdpoly)-1+int(e>0)
    bad+=int(len(f)!=len(gcdpoly)or e>=2)
   D0=g-sum(sum(m>0 for m in mu)+int(e>0)for mu,h,e in meta)
   b0=max([0]+[sum(mu[j]>=2 for mu,h,e in meta)for j in range(len(roots))]+[sum(e>=2 for mu,h,e in meta),sum(h>0 for mu,h,e in meta)])
   assert D==D0 and bad==b0
   assert g+max(bad,math.ceil(D/F.q))==g+max(b0,math.ceil(D0/F.q))
   S['rank_values']+=1
  print(json.dumps(S,sort_keys=True),flush=True)
 print('PASS')
if __name__=='__main__':main()
