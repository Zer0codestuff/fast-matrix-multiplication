#!/usr/bin/env python3
"""Independent FMMQ1 parser and every-coefficient verification over Z or Q."""
from pathlib import Path
from itertools import product
from math import lcm,gcd
from collections import defaultdict
import gzip,hashlib,json,sys

def certify(f):
    b=gzip.open(f,'rb').read();lines=b.decode('ascii').splitlines();header=lines[0].split()
    assert header[0]=='FMMQ1'
    n,m,k,r=map(int,header[1:]);assert n==m==k and len(lines)==r+1
    d=n*n;T=[];D=1;nnz=0
    for l in lines[1:]:
        a=iter(map(int,l.split()));w,z=next(a),next(a);assert w and z>0
        U=[]
        for h in range(3):
            s=next(a);assert s>0;V={}
            for _ in range(s):
                i,j=next(a),next(a);assert 0<=i<d and j and i not in V;V[i]=j
            U.append(V)
        assert next(a,None)is None
        g=gcd(w,z)
        for A in U:
            t=gcd(*A.values());g=gcd(z,g*t)
        D=lcm(D,z//g)
        w0=w//g if w%g==0 else None
        U0=U
        if w0 is None:
            R=g;d0=gcd(w,R);R//=d0;w0=w//d0;U0=[]
            for A in U:
                d0=gcd(gcd(*A.values()),R);R//=d0
                U0.append({i:x//d0 for i,x in A.items()})
            assert R==1
        T.append((w0,z//g,U0));nnz+=sum(map(len,U0))
    M=defaultdict(int)
    for w,z,(A,B,C) in T:
        v=w*(D//z)
        for (i,a),(j,b),(k,c)in product(A.items(),B.items(),C.items()):
            M[(i*d+j)*d+k]+=v*a*b*c
    checked=0
    for i in range(d):
        h,t=divmod(i,n)
        for j in range(d):
            tb,g=divmod(j,n);z=(i*d+j)*d
            target=g*n+h if t==tb else -1
            for k in range(d):
                assert M.get(z+k,0)==(D if k==target else 0),(i,j,k)
                checked+=1
    assert checked==d**3
    return dict(name=f.name,size=n,products=r,ring='Z'if D==1 else'Q',equations=checked,violations=0,coefficients=nnz,denominator=D,sha256=hashlib.sha256(gzip.open(f,'rb').read()).hexdigest())

if __name__=='__main__':
    for f in map(Path,sys.argv[1:]):print(json.dumps(certify(f),sort_keys=True),flush=True)
