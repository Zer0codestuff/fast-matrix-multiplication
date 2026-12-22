#!/usr/bin/env python3
'''Exact binary commutator lower-bound pilot on genuine residual cores.'''
from pathlib import Path
from itertools import product,combinations
import json,random,time
from fmm_a2018_KW25_binary_full_shell import tensor,slices
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,rank


def rows(x,n):return [((x>>(n*i))&((1<<n)-1))for i in range(n)]
def mul1(B,i):
 z=0
 for j in inds(i):z^=B[j]
 return z

def inv(M):
 a=[[v,1<<i]for i,v in enumerate(M)];d=len(M)
 for i in range(d):
    z=next((k for k in range(i,d)if a[k][0]>>i&1),None)
    if z is None:return None
    a[i],a[z]=a[z],a[i]
    for k in range(d):
        if k!=i and a[k][0]>>i&1:a[k][0]^=a[i][0];a[k][1]^=a[i][1]
 return [y for x,y in a]

def main():
 J=json.load(open('FMM-A2146-open-direct-components-jobs.json'));R=[];rng=random.Random(2179)
 for A in J:
    d=tuple(A['d']);target=A['n'];h=next(i for i in range(3)if d[(i+1)%3]==d[(i+2)%3]);T=tensor(A['terms']);S,m,n=slices(T,d,h);assert m==n
    k=d[h];B=[0]
    for v in S:B.extend(x^v for x in B[:])
    M=[(i,x)for i,x in enumerate(B)if rank(rows(x,n))==n];print(target,'shape',d,'held',h,'invertible slices',len(M),'of',len(B),flush=True)
    best=0;L=[];wn=None;anchor=M[:12]+rng.sample(M,min(len(M),32));num=0
    for a,A0 in anchor:
        C=inv(rows(A0,n));Q0=[None]*len(B)
        def N(i):
            if Q0[i] is None:Q0[i]=[mul1(C,x)for x in rows(B[i],n)]
            return Q0[i]
        for b,c in list(combinations([1<<j for j in range(k)],2))+[(rng.randrange(len(B)),rng.randrange(len(B)))for i in range(1200)]:
            if b==c:continue
            x=N(b);y=N(c);v=[mul1(y,xx)^mul1(x,yy) for xx,yy in zip(x,y)];r=rank(v);num+=1
            if r>best:best=r;wn=[a,b,c,r];print('commutator',target,h,wn,'lower',n+(r+1)//2,flush=True)
            if n+(best+1)//2>=target:break
        if n+(best+1)//2>=target:break
    R.append(dict(shape=d,oldrank=target,axis=h,regular_slices=len(M),commutator=wn,lower=n+(best+1)//2 if M else None,trials=num))
 print(R,flush=True)
 Path('FMM-A2179-open-cores-commutator-exact-lower-result.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':main()
