"""Recompute every modular coefficient and certify rational lifting of every projection."""
import functools,itertools,json,time
from pathlib import Path
from fractions import Fraction
import numpy as np
import flint,sympy as sp
Z=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'));B=Z['bank'];d0,d1=map(len,B[0])
X=json.load(open('FMM-A1153-fast-three-missing-slices-1.json'));C=X['candidates'];assert X['full_coverage']
XS=Z['bank_coordinates'];YS=Z['target_coordinates']
P=103;IJ=list(itertools.combinations_with_replacement(range(3),2))
def mod(x):
    y=Fraction(x);return y.numerator*pow(y.denominator%P,-1,P)%P
@functools.lru_cache(maxsize=5000)
def ann(side,J):
    M=[B[j][side]for j in J];d=d0 if side==0 else d1
    assert M
    G,r=flint.nmod_mat([[x%P for x in v]for v in M],P).rref()
    rr=flint.fmpz_mat(M).rank()
    Y=[[int(x)for x in q]for q in G.tolist()];Q=[next(i for i,x in enumerate(v)if x)for v in Y[:r]]
    S=[]
    for i in range(d):
        if i in Q:continue
        row=[0]*d;row[i]=1
        for j,k in enumerate(Q):row[k]=-Y[j][i]%P
        S.append(row)
    A=np.array(S,dtype=np.int64).reshape(-1,d)
    assert not np.any((A@np.array(M,dtype=np.int64).T)%P)
    return A,r,rr
def coeff(G,i,j,k,l):
    row=[]
    for a,b in IJ:
        t=G[a][i,k]*G[b][j,l]-G[a][i,l]*G[b][j,k]
        if a!=b:t+=G[b][i,k]*G[a][j,l]-G[b][i,l]*G[a][j,k]
        row.append(int(t%P))
    return row
cor=[];bad=[];cnt=0;curr=None;states=0;exact_pivots=0;tail=None
with Path('FMM-A1158-three-slope-modular-1.log').open()as file:
 for l in file:
    a=l.split()
    if a[0]=='TOTAL':tail=list(map(int,a[1:]));break
    if a[0]=='C':
        j,_,k=map(int,a[1:]);assert j==states
        U=C[j];I=U['bank_indices'];assert len(I)==17 and U['rank']==17
        M=flint.fmpq_mat([[row[i]for i in I]+v for row,v in zip(XS,YS)]);_,r=M.rref()
        assert r==20
        Y=[np.array([[mod(x)for x in row]for row in U[p]],dtype=np.int64)for p in ('missing_slice','second_missing_slice','third_missing_slice')]
        curr=[j,k,I,Y,[]];states+=1
    else:
        assert a[0]=='W';m,i,j,k,l,rr,ss,*f=map(int,a[1:])
        t,c,I,Y,cols=curr
        J=tuple(I[i]for i in range(len(I))if m>>i&1);K=tuple(v for v in I if v not in J)
        A,r,er=ann(0,J);B0,s,es=ann(1,K)
        assert r==rr and s==ss
        G=[A@q@B0.T%P for q in Y];f0=coeff(G,i,j,k,l);assert f0==f
        if r==er and s==es:cols.append(f0)
        else:bad.append([t,m,rr,ss,er,es])
        cnt+=1;exact_pivots+=(r==er and s==es)
        if c==4 and len(cols)==4:
            assert flint.nmod_mat(cols,P).rank()==4
            cor.append(t)
            if len(cor)%500==0:print('checked',len(cor),cnt,flush=True)
assert tail is not None and tail[0]==tail[1]==states==len(C)
bad0=sorted(set(range(len(C)))-set(cor))
out=dict(helpers=Z['helpers'],side=1,verified_cases=len(cor),total_cases=states,coefficient_vectors=cnt,
         vectors_with_prime_unit_lift=exact_pivots,bad_indices=bad0,nonunit_reports=bad,all_verified=not bad0)
with Path('FMM-A1159-independent-all-three-slope-modular-cover.json').open('x')as file:json.dump(out,file,indent=2);file.write(chr(10))
print(out,flush=True)
