"""Sharp denominator-two D4-coordinate context projections and their exact square."""
from fractions import Fraction as Q
from itertools import product
from math import gcd,lcm
from pathlib import Path
import hashlib,json,gzip
from context import find,check
P=Path(__file__).parent

def primitive(z):
 d=lcm(*(q.denominator for q in z));z=[int(q*d)for q in z];k=gcd(*z);assert k;return [a//k for a in z],Q(k,d)

def encode(m,n,terms,name):
 def vec(t):z=sorted((i,x)for i,x in t.items()if x);return ' '.join(map(str,[len(z),*(n for p in z for n in p)]))
 T=[f'FMMQ1 {m} {n} 1 {len(terms)}']
 for w,U,V,W in terms:T.append(f'{w.numerator} {w.denominator} {vec(U)} {vec(V)} {vec(W)}')
 raw=('\n'.join(T)+'\n').encode();(P/name).write_bytes(gzip.compress(raw,mtime=0));return hashlib.sha256(raw).hexdigest()

def square(T):
 S=[]
 for (w,A,B,C),(q,D,E,F) in product(T,repeat=2):
  U={((x//9)*4+y//9)*81+(x%9)*9+y%9:a*b for (x,a),(y,b)in product(A.items(),D.items())}
  V={x*9+y:a*b for (x,a),(y,b)in product(B.items(),E.items())}
  W={x*4+y:a*b for (x,a),(y,b)in product(C.items(),F.items())}
  S.append((w*q,U,V,W))
 return S

if __name__=='__main__':
 J=check(*find());T=[];D=[];Q0=[]
 for i,u in enumerate(J['rays']):
  # G=(e0-e3,e1-e3,e2-e3,2e3) has columns a D4 basis.
  a,b=primitive([Q(x-u[-1])for x in u[:3]]+[Q(2*u[-1])]);c,d=primitive([*map(Q,u[:3]),Q(sum(u),2)]);w=b*d/J['norm_squared'][i];assert w.denominator<=2
  K=[[w*x*y for y in a]for x in c];assert all(k.denominator<=2 for row in K for k in row);D.append(K);Q0.append([a,c,int(2*w)])
  for j in J['contexts'][i]:T.append((w,{9*x+j:v for x,v in enumerate(a)if v},{j:1},{x:v for x,v in enumerate(c)if v}))
 for e in J['bases']:
  for i,j in product(range(4),repeat=2):assert sum(D[x][i][j]for x in e)==int(i==j)
 S=square(T);Z=[]
 for m,n,A,name in [(4,9,T,'4x9x1_m36_D4_Q.txt.gz'),(16,81,S,'16x81x1_m1296_D4_Q.txt.gz')]:
  Z.append(dict(shape=[m,n,1],rank=len(A),primitive_contraction_width=2 if m==4 else 4,denominator=lcm(*(q[0].denominator for q in A)),uncompressed_sha256=encode(m,n,A,name)))
 print(json.dumps(dict(context_coefficient_checks=144,factors=Q0,interpretation='integer row and column vectors with scalar weight final integer / 2',schemes=Z),indent=2))
