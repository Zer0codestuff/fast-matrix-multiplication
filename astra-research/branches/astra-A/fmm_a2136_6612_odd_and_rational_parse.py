#!/usr/bin/env python3
'''Parse the integer numerators of the actual dyadic LRP, without evaluating code.'''
from pathlib import Path
from itertools import product
import bz2,re,ast,hashlib,json

def transpose(x,n,m):return [x[i*m+j]for j,i in product(range(m),range(n))]

def check(F,dim,d):
 m,n,p=dim;W2=m*p;B2=n*p;
 R=[0]*(m*n*B2*W2)
 for t in F:
    U,B,W=[[(i,x)for i,x in enumerate(v)if x]for v in t]
    for (a,u),(b,v),(w,z) in product(U,B,W):R[(a*B2+b)*W2+w]+=u*v*z
 return all(R[(a*B2+b)*W2+w]==d*int(a%n==b//p and w==a//n*p+b%p) for a,b,w in product(range(m*n),range(B2),range(W2)))

def data8(src,dim=(6,6,12)):
 h=Path(src).read_bytes();s=bz2.decompress(h).decode();X=[];den=[]
 for n,m,R in re.findall(r'Matrix\((\d+),\s*(\d+),\s*(\[\[[-\d,/\[\] ]+\]\])\)',s):
    n,m=int(n),int(m);d=8 if '/' in R else 1
    S=ast.literal_eval(re.sub(r'-?\d+(?:/\d+)?',lambda a: str((int(a[0].split('/')[0])*d)//int(a[0].split('/')[1])) if '/' in a[0]else str(int(a[0])*d),R))
    assert len(S)==n and all(len(r)==m for r in S);X.append(S);den.append(d)
 assert len(X)==3 and den==[1,8,8];X[2]=list(map(list,zip(*X[2])));m,n,p=dim;u=[(m,n),(n,p),(m,p)]
 Y=[]
 for h in product(range(2),repeat=3):
    F=[tuple(transpose(V,u[j][1],u[j][0])if h[j]else V for j,V in enumerate(t))for t in zip(*X)]
    if check(F,dim,64):Y.append((h,F))
 assert len(Y)==1
 return Y[0][1],Y[0][0],hashlib.sha256(Path(src).read_bytes()).hexdigest()

if __name__=='__main__':
 src='FMM-A2135-Lille-6612-280-LRP.bz2';F,o,sha=data8(src);print(len(F),o,sha)
 Path('FMM-A2136-6612-dyadic-source-verified.json').write_text(json.dumps(dict(source=src,sha=sha,terms=len(F),orient=o,divisor=64,coefficients=36*72*72))+'\n')
