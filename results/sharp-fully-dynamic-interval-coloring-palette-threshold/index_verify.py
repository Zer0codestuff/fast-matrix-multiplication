import random, json
from collections import Counter
C=Counter()
def ck(s,v,n=1):
 assert v,s;C[s]+=n
class Node:
 __slots__=('key','end','left','right','ht','size','mx')
 def __init__(self,key,end):self.key=key;self.end=end;self.left=self.right=None;self.ht=self.size=1;self.mx=end
def h(x):return x.ht if x else 0
def sz(x):return x.size if x else 0
def mx(x):return x.mx if x else -10**30
def fix(x):x.ht=1+max(h(x.left),h(x.right));x.size=1+sz(x.left)+sz(x.right);x.mx=max(x.end,mx(x.left),mx(x.right));return x
def rotR(x):y=x.left;x.left=y.right;y.right=fix(x);return fix(y)
def rotL(x):y=x.right;x.right=y.left;y.left=fix(x);return fix(y)
def balance(x):
 if not x:return x
 fix(x)
 if h(x.left)>h(x.right)+1:
  if h(x.left.left)<h(x.left.right):x.left=rotL(x.left)
  return rotR(x)
 if h(x.right)>h(x.left)+1:
  if h(x.right.right)<h(x.right.left):x.right=rotR(x.right)
  return rotL(x)
 return x
def put(x,key,end):
 if not x:return Node(key,end)
 if key<x.key:x.left=put(x.left,key,end)
 elif key>x.key:x.right=put(x.right,key,end)
 else:raise AssertionError('duplicate key')
 return balance(x)
def pop(x,key):
 assert x
 if key<x.key:x.left=pop(x.left,key)
 elif key>x.key:x.right=pop(x.right,key)
 else:
  if not x.left:return x.right
  if not x.right:return x.left
  y=x.right
  while y.left:y=y.left
  x.key,x.end=y.key,y.end;x.right=pop(x.right,y.key)
 return balance(x)
def rank(x,key):
 r=0
 while x:
  if key<=x.key:x=x.left
  else:r+=1+sz(x.left);x=x.right
 return r
def extreme(x,lo,hi,thr,left):
 # Canonical disjoint subtrees of key interval; pass exact lower/upper
 # ancestral exclusive bounds. A fully enclosed subtree is tested by mx.
 def full(y):
  while y:
   assert y.mx>thr
   first=y.left if left else y.right;second=y.right if left else y.left
   if mx(first)>thr:y=first
   elif y.end>thr:return y.key
   else:y=second
  raise AssertionError('max witness')
 def rec(y,a,b):
  if not y or y.mx<=thr:return None
  if b is not None and b<=lo or a is not None and a>=hi:return None
  if a is not None and a>=lo and b is not None and b<=hi:return full(y)
  if left:
   res=rec(y.left,a,y.key)
   if res is not None:return res
   if lo<y.key<hi and y.end>thr:return y.key
   return rec(y.right,y.key,b)
  res=rec(y.right,y.key,b)
  if res is not None:return res
  if lo<y.key<hi and y.end>thr:return y.key
  return rec(y.left,a,y.key)
 return rec(x,None,None)
BIG=10**30
class Index:
 def __init__(self):self.st=self.en=None;self.I={}
 def add(self,i,iv):l,r=iv;self.st=put(self.st,(l,i),r);self.en=put(self.en,(r,i),r);self.I[i]=iv
 def rem(self,i):l,r=self.I.pop(i);self.st=pop(self.st,(l,i));self.en=pop(self.en,(r,i))
 def degree(self,l,r,i=None):return rank(self.st,(r,-BIG))-rank(self.en,(l,BIG))-int(i in self.I if i is not None else False)
 def end(self,l,r,i,left):
  lo=(-BIG,-BIG);hi=(r,-BIG)
  if i is None:return extreme(self.st,lo,hi,l,left)
  k=(l,i)
  a,b=((lo,k),(k,hi)) if left else ((k,hi),(lo,k))
  z=extreme(self.st,*a,l,left)
  return z if z is not None else extreme(self.st,*b,l,left)
 def report(self,l,r,i=None,cap=100000):
  lo=(-BIG,-BIG);hi=(r,-BIG);out=[]
  while len(out)<cap:
   z=extreme(self.st,lo,hi,l,True)
   if z is None:break
   lo=z
   if z[1]!=i:out.append(z)
  return out
 def audit(self):
  def walk(x,lo,hi):
   if not x:return 0,0,-10**30
   ck('avl_order',lo<x.key<hi)
   a,b,c=walk(x.left,lo,x.key);d,e,f=walk(x.right,x.key,hi)
   ck('avl_height_balance',abs(a-d)<=1 and x.ht==1+max(a,d));ck('avl_count',x.size==1+b+e);ck('avl_max_endpoint',x.mx==max(x.end,c,f));return x.ht,x.size,x.mx
  ck('tree_population_agrees',walk(self.st,(-BIG,-BIG),(BIG,BIG))[1]==len(self.I) and walk(self.en,(-BIG,-BIG),(BIG,BIG))[1]==len(self.I))
 def check(self,l,r,i=None,cap=100000):
  literal=sorted((a,j) for j,(a,b) in self.I.items() if j!=i and a<r and b>l)
  ck('exact_degree',self.degree(l,r,i)==len(literal));ck('exact_leftmost',self.end(l,r,i,True)==(literal[0] if literal else None));ck('exact_rightmost',self.end(l,r,i,False)==(literal[-1] if literal else None));ck('exact_bounded_report',self.report(l,r,i,cap)==literal[:cap],len(literal[:cap])+1)
rng=random.Random(437)
for seed in range(50):
 x=Index();nextid=0
 for t in range(180):
  if x.I and (rng.randrange(4)==0 or len(x.I)>50):x.rem(rng.choice(sorted(x.I)))
  else:
   l=rng.randrange(-12,33);r=l+rng.randrange(1,80);x.add(nextid,(l,r));nextid+=1
  x.audit()
  for _ in range(3):
   l=rng.randrange(-20,110);r=l+rng.randrange(1,100);x.check(l,r,cap=rng.randrange(1,15))
  if x.I:
   i=rng.choice(sorted(x.I));x.check(*x.I[i],i,3)
# Large actual leaf bank, degree huge but extreme queries and bounded reporting.
for n in (100,501,2048):
 x=Index()
 for i in range(n):x.add(i,(4*i,4*i+1))
 x.add(n,(-1,4*n));x.check(*x.I[n],n,4);x.audit()
 for i in (0,n//2,n-1):x.check(*x.I[i],i,4)
 x.rem(n);x.check(0,4*n,None,4);x.audit()
print(json.dumps({'checks':dict(sorted(C.items())),'total':sum(C.values()),'scope':'exact mutable comparison search-tree interval queries; no measured time'},sort_keys=True,indent=2))
