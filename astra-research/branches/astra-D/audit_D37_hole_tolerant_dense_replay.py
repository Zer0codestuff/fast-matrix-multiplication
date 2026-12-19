"""Independent integer-cleared end-to-end samples of the exact 12691-term witness."""
from pathlib import Path
from math import lcm
from fractions import Fraction
from random import Random
from itertools import product
import gzip,sys,json,hashlib

def run(path,out):
 H=hashlib.sha256();D=1
 with gzip.open(path,'rb')as f:
    s=f.readline();H.update(s);_,a,b,c,n=s.split();a,b,c,n=map(int,(a,b,c,n));k=0
    for s in f:
       H.update(s);nu,de,*_=s.split(None,2);D=lcm(D,int(de));k+=1
    assert k==n
 R=Random(475001);cases=[]
 for _ in range(3):
    A=[R.randint(-3,4)for k in range(a*b)];B=[R.randint(-3,4)for k in range(b*c)]
    cases.append((A,B,[0]*(a*c)))
 with gzip.open(path,'rb')as f:
    f.readline()
    for s in f:
       L=iter(map(int,s.split()));nu,de=next(L),next(L);q=D//de*nu;assert q*de==D*nu
       U=[]
       for j in range(3):
          m=next(L);U.append([(next(L),next(L))for _ in range(m)])
       assert next(L,None)is None
       for A,B,C in cases:
          z=q*sum(A[i]*v for i,v in U[0])*sum(B[i]*v for i,v in U[1])
          for i,v in U[2]:C[i]+=z*v
 for A,B,C in cases:
    assert C==[D*sum(A[i*b+j]*B[j*c+k]for j in range(b))for k,i in product(range(c),range(a))]
 info=dict(shape=(a,b,c),active=n,integer_matrix_trials=len(cases),outputs=len(cases)*a*c,clearing_bits=D.bit_length(),sha256_uncompressed=H.hexdigest())
 out.write_text(json.dumps(info,indent=2)+'\n');print(info,flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]))
