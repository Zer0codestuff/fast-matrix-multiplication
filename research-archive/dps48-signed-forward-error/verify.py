#!/usr/bin/env python3
"""Standard-library-only replay; pass a directory of six pinned public files."""
import ast,collections,hashlib,json,sys
from itertools import product
from fractions import Fraction as Q
from math import lcm
from pathlib import Path

HERE=Path(__file__).resolve().parent
def read(name):return json.loads((HERE/name).read_text())
def sms(text):
 rows=[l.split() for l in text.splitlines() if l.strip() and not l.startswith('#')]
 m,n=map(int,rows[0][:2]); A=[[Q(0)]*n for _ in range(m)]
 for x,y,z in rows[1:]:
    i,j=int(x),int(y)
    if i and j:A[i-1][j-1]=Q(z)
 return A

def parse(text,n,r):
 tab={}
 for i in range(n):
    v=tuple(Q(i==j) for j in range(n));tab['i'+str(i)]=(v,v,0)
 counts=collections.Counter()
 def form(x):
    if isinstance(x,ast.Name):return tab[x.id]
    if isinstance(x,ast.UnaryOp):
       u,v,d=form(x.operand); assert isinstance(x.op,(ast.UAdd,ast.USub))
       return ((tuple(-x0 for x0 in u)if isinstance(x.op,ast.USub) else u),v,d)
    assert isinstance(x,ast.BinOp)
    if isinstance(x.op,(ast.Add,ast.Sub)):
       u,v,d=form(x.left);a,b,e=form(x.right)
       s=-1 if isinstance(x.op,ast.Sub) else 1
       counts['add']+=1
       return tuple(c+s*f for c,f in zip(u,a)),tuple(c+f for c,f in zip(v,b)),1+max(d,e)
    assert isinstance(x.op,(ast.Mult,ast.Div)) and isinstance(x.right,ast.Constant) and type(x.right.value)==int
    s=Q(x.right.value) if isinstance(x.op,ast.Mult) else Q(1,x.right.value)
    assert s and abs(s.numerator).bit_count()==1 and s.denominator.bit_count()==1
    counts['scale']+=1
    u,v,d=form(x.left);return tuple(s*q for q in u),tuple(abs(s)*q for q in v),d
 for line in text.splitlines():
    if not line.strip():continue
    assert line.endswith(';')and ':=' in line
    k,f=line[:-1].split(':=',1)
    assert k[0] in 'oyxz' and k[1:].isdigit() and k not in tab
    tab[k]=form(ast.parse(f,mode='eval').body)
 R=[tab['o'+str(i)]for i in range(r)]
 return [[v[0][i]for i in range(n)]for v in R], [v[1]for v in R],max(v[2]for v in R),counts

def gram(A):return [[sum(x*y for x,y in zip(u,v))for v in A]for u in A]
def pd(A):
 d=lcm(*(x.denominator for row in A for x in row));B=[[int(d*x)for x in row]for row in A];w=1
 for i in range(len(B)):
    x=B[i][i];assert x>0
    for j in range(i+1,len(B)):
       for k in range(i+1,len(B)):
          a,b=divmod(B[j][k]*x-B[j][i]*B[i][k],w);assert b==0;B[j][k]=a
    w=x

def cert(K,w,root):
 assert min(w)>0
 pd([[root*root*int(i==j)/w[i]-K[i][j]for j in range(len(w))]for i in range(len(w))])

def main(data):
 for f,h in read('data-hashes.json').items():
    b=(data/f).read_bytes();assert hashlib.sha256(b).hexdigest()==h,f
 p='4x4x4_48-accurate_'
 M=[sms((data/(p+k+'.sms')).read_text())for k in 'LRP']
 Z=[parse((data/(p+k+'.slp')).read_text(),n,r)for k,n,r in [('L',16,48),('R',16,48),('P',48,16)]]
 assert [r[0]for r in Z]==M
 H=[r[2]for r in Z];assert H==[6,7,8]
 assert [r[3]['add']for r in Z]==[80,68,108] and [r[3]['scale']for r in Z]==[4,8,16]
 trans=lambda W:[tuple(c[4*j+i]for i,j in product(range(4),repeat=2))for c in zip(*W)]
 A=[M[0],M[1],trans(M[2])]
 P=[Z[0][1],Z[1][1],trans(Z[2][1])]
 for i,j,k in product(range(16),repeat=3):
    q=sum(a[i]*b[j]*c[k]for a,b,c in zip(*A))
    assert q==int(i%4==j//4 and j%4==k//4 and k%4==i//4)
 W=read('term-weights.json')
 C=read('certificate.json');L=[[gram(U),gram(V)]for U,V in zip(A,P)]
 av=list(map(Q,W['frobenius']))
 roots=[Q(d['Q'])for d in C['mixed_Frobenius_eigen_roots']]
 for u,q in zip(L[2],roots[:2]):cert(u,[1/a for a in av],q)
 for (U,V),q in zip(product(L[0],L[1]),roots[2:]):
    J=[[u*v for u,v in zip(a,b)]for a,b in zip(U,V)]
    cert(J,av,q)
 E=[]
 for x,z in enumerate(C['mixed_max_entry_eigen_roots']):
    ids=[i for i in range(48)if A[2][i][x]]
    assert all(P[2][i][x]==abs(A[2][i][x])for i in range(48))
    ds=list(map(Q,W['entry'][x]));assert len(ds)==len(ids)
    ws=[abs(A[2][i][x])for i in ids]
    arr=[]
    for j in range(2):
       w=[t*s if j==0 else t/s for t,s in zip(ws,ds)]
       vals=[Q(v['Q'])for v in z[j]]
       for U,q in zip(L[j],vals):cert([[U[i][h]for h in ids]for i in ids],w,q)
       arr.append(vals)
    E.append(arr)
 c,cp,a,ab,ba,ap=roots
 for case in C['finite_exact_certificates']:
    u=Q(case['u']);a0,b0,c0=[(1+u)**n-1 for n in H]
    if case['mode']=='Frobenius':
       g=c*a;f=(c+c0*cp)*(a+b0*ab+a0*ba+a0*b0*ap);h=f-g
    else:
       gg=[l[0]*r[0]for l,r in E]
       ff=[(1+c0)*(l[0]+a0*l[1])*(r[0]+b0*r[1])for l,r in E]
       g,f,h=max(gg),max(ff),max(x-y for x,y in zip(ff,gg))
    assert g==Q(case['leading_signed_bound'])
    assert f<Q(case['base'])**2
    assert 1+h/(u*(g-1))<case['prefactor']
 print('PASS: 2304 linear coefficient matches; 4096 Brent coefficients; all signed and mixed Gram and rounding constants.')

if __name__=='__main__':main(Path(sys.argv[1]))
