from pathlib import Path
import re
def dy(a,b):return sum(b<<(5*i) for i in range(4) if (a>>i)&1)
def rank(V):
 R={}
 for x in V:
  while x:
   k=x.bit_length()-1
   if k not in R:R[k]=x;break
   x^=R[k]
 return len(R)
def span(V):
 S={0}
 for x in V:S.update({y^x for y in S})
 return S
def fac(x):
 v={x>>(5*i)&31 for i in range(4)}-{0}
 if len(v)!=1:return None
 b=v.pop();return (sum(1<<i for i in range(4) if x>>(5*i)&31),b)
def catalogue(A,B):
 W=[dy(a,b)for a,b in zip(A,B)]
 A=[]
 for j in range(1,1<<len(W)):
  x=0
  for i,t in enumerate(W):
   if j>>i&1:x^=t
  u=fac(x)
  if u:A.append(u)
 return A
out=[]
for l in Path('binary425-D623-size34-raw-cert.log').read_text().splitlines():
 if not l.startswith('BOTH '):continue
 c,l=l.split(' A ');assert c=='BOTH common 2'
 a,l=l.split(' B ');b,l=l.split(' TRACE ');t,l=l.split(' HIGH ')
 h,l=l.split(' DIAG ');d,l=l.split(' KNOWN ');v,l=l.split(' LOW ');o,r=l.split(' RANKS ')
 a,b,t,d,o,r=[list(map(int,z.split()))for z in [a,b,t,d,o,r]]
 h=[tuple(map(int,z.split(',')))for z in h.split()]
 v=[tuple(map(int,z.split(',')))for z in v.split()]
 X=catalogue(a[:3],b[:3]);Y=catalogue(a[3:],b[3:])
 F=span([x|(f<<20)for x,f in v])
 L=span(o);assert rank(o)==5 and len(F)==1<<r[0] and len(F)==len({x&((1<<20)-1)for x in F})
 assert rank([dy(x,y)for x,y in zip(a,b)]+[x for x,f in v])==7+r[0]
 m={x&((1<<20)-1):x>>20 for x in F}
 for i,(p,q)in enumerate(h):
  x,u=X[p];y,w=Y[q]
  assert x!=y and u!=w
  f=(dy(x,u) not in L)|((dy(y,w) not in L)<<1)
  assert m[dy(x^y,u^w)]==f and d[i]==dy(x,w)
 for q,(tags,v0) in enumerate(zip([X,Y],t),1):
  T=[((a,b),dy(a,b))for a,b in tags if dy(a,b) not in L]
  bit=1<<(q-1)
  assert any(m.get(v0^x)==bit and fac(v0^x) and fac(v0^x)[0]==a and fac(v0^x)[1]!=b for (a,b),x in T)
  assert any(f==bit and x0 and any(x0[1]==b and x0[0]!=a for (a,b),y in T) for x,f in m.items() if (x0:=fac(x)))
 S=o+[x for x,f in m.items()if not f]+t
 assert rank(S)==r[1] and rank(S+d)==r[2] and r[2]-r[1]<8
 out.append(r[2]-r[1])
assert len(out)==18
print(dict(certificates=len(out),raw_diagonal_hist={i:out.count(i)for i in sorted(set(out))}))
