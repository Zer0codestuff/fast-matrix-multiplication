#!/usr/bin/env python3
"""Independent pure-integer replay for A2191/A2192 weights and F2 slice ranks."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,math,hashlib
from fractions import Fraction

def gf16(a,b):
    v=0
    while b:
       if b&1:v^=a
       a<<=1
       if a&16:a^=19
       b>>=1
    return v
M=[[gf16(x,y)for y in range(16)]for x in range(16)]
I=[0]+[a.index(1)for a in M[1:]]

def rk(X,p=2):
 A=[list(x)for x in X];n=len(A[0]);r=0
 for j in range(n):
    k=next((k for k in range(r,len(A))if A[k][j]),None)
    if k is None:continue
    A[k],A[r]=A[r],A[k];bn=A[r];v=I[bn[j]]
    for k in range(r+1,len(A)):
       dst=A[k];w=gf16(dst[j],v)
       if w:
        pro=M[w]
        for c in range(j+1,n):dst[c]^=pro[bn[c]]
    r+=1
 return r

def bkr(X):
 D={}
 for q in X:
    w=sum(b<<i for i,b in enumerate(q))
    while w:
      p=(w&-w)
      if p not in D:D[p]=w;break
      w^=D[p]
 return len(D)

def replay(src):
 J=next(x for x in json.load(open('FMM-A2146-open-direct-components-jobs.json'))if x['n']==17)
 d=J['d'];m,k,n=d;N=1<<k;T=[[[0]*n for _ in range(m)] for _ in range(k)]
 for x,y,z in J['terms']:
    for a,b,c in product(range(m),range(k),range(n)):
       T[b][a][c]^=(x>>a&1)*(y>>b&1)*(z>>c&1)
 Icache={0:[[0]*n for _ in range(m)]}
 def S(i):
    if i not in Icache:
      j=i&-i;v=T[j.bit_length()-1];u=S(i^j)
      Icache[i]=[[a^b for a,b in zip(x,y)]for x,y in zip(u,v)]
    return Icache[i]
 def kr2(A,B):
    return max(rk([[a^M[t][b]for a,b in zip(x,y)]for x,y in zip(A,B)],16)for t in range(16))
 J=json.load(src.open());extra=J.get('cap');z=J['dual'];den=[0]*(N-1);num=0;rule={}
 if src.name.startswith('FMM-A2191'):
    z=[['A']+r for r in z]
 for row in z:
    kind=row[0]
    if kind=='M':
       _,(a,b,c,d),lb,w=row;A,B,C,D=map(S,(a,b,c,d))
       L=[u+v for u,v in zip(A,C)]+[u+v for u,v in zip(B,D)]
       assert bkr(L)==lb
       def coeff(q):
          z,y,v,s= [(q&i).bit_count()%2 for i in (a,b,c,d)]
          return int(bool(z|y|v|s))+(z*s^y*v)
       cls='2x2'
    else:
       _,X,t,g,lb,w=row;f=[S(i)for i in X];sz=len(X)
       def coeff(q):
          return g*any((q&i).bit_count()%2 for i in X)-((q&t).bit_count()%2)
       if sz==1:
          assert t==0
          r=bkr(f[0])
          if g==1:assert lb==r
          else:
              assert extra is not None and g==-1 and lb==m+n-2*extra-r
          cls='slice'
       elif sz in (3,7):
          basis=[]
          for x in X:
             if bkr([[i>>k&1 for k in range(10)]for i in basis+[x]])>len(basis):basis.append(x)
          assert len(basis) in (2,3) and sz==2**len(basis)-1
          basal=[S(i)for i in basis];flat=[v for A in basal for v in A];l=bkr(flat);assert l==bkr(list(zip(*flat)))
          flat2=[v for A in basal for v in zip(*A)];r=bkr(flat2);assert r==bkr(list(zip(*flat2)))
          if g==2:
             assert t in X and lb==l+r-bkr(S(t));cls='negative_slice'
          elif sz==3:
             assert t==0
             nr=kr2(*basal);W=[bkr(A)for A in f]
             old=max(l,r)+(l==r and sum(W)!=2*l)
             if g==1:assert lb==max(old,l+r-nr);cls='pencil'
             else:assert extra is not None and g==-1 and lb==-(nr+2*extra-m-n);cls='upper_pencil'
          else:
             assert g==1 and t==0
             A,B,C=basal;Z=[[0]*n for _ in range(m)]
             K=[q+v+w for q,v,w in zip(Z,C,B)]+[q+v+w for q,v,w in zip(C,Z,A)]+[q+v+w for q,v,w in zip(B,A,Z)]
             assert lb==(bkr(K)+1)//2;cls='koszul'
       else:
          assert t==0 and extra is not None and sz==N-1 and g==-1 and lb==-extra;cls='cap'
    assert w>0
    for q in range(1,N):den[q-1]+=w*coeff(q)
    num+=w*lb;rule[cls]=rule.get(cls,0)+1
 D=max(den)
 R=Fraction(num,D)
 print(src.name,'rules',rule,'verified',R,float(R),flush=True)
 assert num>0 and D>0
 return dict(file=src.name,sha=hashlib.sha256(src.read_bytes()).hexdigest(),types=rule,capacity=D,numerator=num,ratio=str(R),F2_lower=(num+D-1)//D)

def main():
 p=argparse.ArgumentParser();p.add_argument('paths',nargs='+');p.add_argument('--tag',default='scan0');a=p.parse_args()
 assert len(set(M[2][1:]))==15 and all(I[1:]);assert all(M[x][I[x]]==1 for x in range(1,16))
 R=[replay(Path(p))for p in a.paths]
 Path(f'FMM-A2193-{a.tag}-weight-proof-independent.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':main()
