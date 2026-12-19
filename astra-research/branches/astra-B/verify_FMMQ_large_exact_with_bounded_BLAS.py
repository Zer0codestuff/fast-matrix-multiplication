"""Deterministic full Brent verifier for arbitrary-size integer FMMQ1 coefficients.
Every BLAS operation has a priori exact binary64 integer semantics under a
centered-residue absolute-sum bound; CRT gives a proof, not sampling.
"""
from pathlib import Path
from itertools import product
import gzip,sys,json,time,math,hashlib
from collections import Counter
from fractions import Fraction as F
import numpy as np
from sympy import prevprime
from install_E51_column_aggregate import load,read

def run(fname):
 p=Path(fname);t0=time.monotonic();h=hashlib.sha256()
 with gzip.open(p,'rb')as f:
    header=f.readline();h.update(header);tag,*S,n=header.decode().split();assert tag=='FMMQ1';S=tuple(map(int,S));n=int(n);T=[]
    for r in f:
        h.update(r);T.append(read(r.decode()))
 assert len(T)==n
 sz=[S[k]*S[(k+1)%3]for k in range(3)];mid=max(range(3),key=sz.__getitem__);left,right=[k for k in range(3)if k!=mid];N=sz[left]*sz[right]
 den=math.lcm(*(w.denominator for w,V in T));wt=[w.numerator*(den//w.denominator)for w,V in T]
 bound=den+sum(abs(w)*math.prod(max(abs(v)for _,v in R)for R in V)for w,(_,V)in zip(wt,T,strict=True));
 mins=tuple([min(v for _,v in W)for _,R in T for W in R]);assert all(t>0 for t in sz)
 aa,bb,cc=S;II=[];JJ=[]
 for i,j,k in product(range(aa),range(bb),range(cc)):
    U=(i*bb+j,j*cc+k,k*aa+i);II.append(U[left]*sz[right]+U[right]);JJ.append(U[mid]);
 I=np.array(II);J=np.array(JJ);assert len(set(zip(II,JJ)))==len(I)
 cap=min(1<<24,2*math.isqrt(((1<<53)-1)//n));modulus=1;primes=[];pi=cap;patterns=[]
 while modulus<=2*bound:
    pi=int(prevprime(pi));assert n*(pi//2)**2<2**53
    R=[np.zeros((n,s),np.int64)for s in sz]
    for i,(_,G)in enumerate(T):
        for k,V in enumerate(G):
            X=R[k][i]
            for j,x in V:X[j]=x%pi
    P=(R[left][:,:,None]*R[right][:,None,:])%pi;P=P.reshape(n,N);P*=np.array([w%pi for w in wt],np.int64)[:,None];P%=pi
    def centered(X):return np.where(X>pi//2,X-pi,X).astype(np.float64)
    Y=centered(P.T)@centered(R[mid]);assert np.isfinite(Y).all() and np.equal(Y,np.rint(Y)).all()
    M=Y.astype(np.int64);M[I,J]-=den%pi;assert not np.any(M%pi),pi
    primes.append(pi);modulus*=pi;print('exact residue',pi,'covered bits',modulus.bit_length(),'required',(2*bound).bit_length(),flush=True)
 out=dict(shape=S,rank=n,denominator=str(den),bound=str(bound),crt_product=str(modulus),primes=primes,sha256_uncompressed=h.hexdigest(),equations=math.prod(sz),violations=0,verification='deterministic full CRT; exact bounded-integer binary64 dot products',seconds=time.monotonic()-t0)
 p.with_name(p.name.removesuffix('.txt.gz')+'.crt-verify.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
if __name__=='__main__':run(sys.argv[1])
