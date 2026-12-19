"""Blocked, independent whole-archive coefficient replay of D88 p5 witness."""
from pathlib import Path
from itertools import product,accumulate
from fractions import Fraction as F
from collections import Counter
import gzip,hashlib,time,json,sys
from math import gcd
import numpy as np
from sympy import Matrix
from audit_E_F03_common_factor import E,D,extract
from audit_D79_cross_group_physical import parse,readpath

M=(46,84,57);Q=(2,4,5);ROOT=D.parents[2]
A=D/'46x84x57_m96031_Q_D88-public-r34-gauged-control.txt.gz';J=json.loads(A.with_name(A.name.removesuffix('.txt.gz')+'-certificate.json').read_text());W=J['partitions'];OFF=[list(accumulate((0,*x)))for x in W];assert tuple(map(sum,W))==M

def transform():
    T,sha=extract(J['source'],Q);G=[Matrix(x)for x in J['gauges']];I=[x.inv()for x in G];U=[];C=Counter()
    for R in T:
       X=[I[j]*Matrix(Q[j],Q[(j+1)%3],lambda a,b:R[j].get((a,b),0))*G[(j+1)%3]for j in range(3)]
       S=[]
       for t in X:
           s={}
           for i,j in product(range(t.rows),range(t.cols)):
               z=t[i,j];assert z.q==1
               if z:s[i,j]=int(z)
           S.append(s)
       for (a,x),(b,y),(c,z)in product(*(M.items()for M in S)):C[a,b,c]+=x*y*z
       U.append(S)
    assert {k:x for k,x in C.items()if x}=={((i,j),(j,k),(k,i)):1 for i,j,k in product(*map(range,Q))}
    return U,sha

def block_recipe(T,clip,G,d):
    e=(d+1)%3;f=(e+1)%3;l=(e+2)%3;common=T[G[0]][e];z=common[min(common)];common={p:F(v,z)for p,v in common.items()};H=tuple((sum if j==d else max)(clip[k][j]for k in G)for j in range(3))
    O=[[]for _ in range(3)]
    def add(j,x,y,ca,cb,S):
        k=(j+1)%3
        for (i,p),z in S.items():
            n,m=min(W[j][i],ca),min(W[k][p],cb)
            if n*m:
                assert F(z).denominator==1
                O[j].append((OFF[j][i],OFF[k][p],x,y,n,m,int(z)))
    add(e,0,0,H[e],H[(e+1)%3],common);start=0
    for i in G:
        C=T[i][e];u=C[min(C)];assert {p:F(v,u)for p,v in C.items()}==common
        V=T[i][l];g=gcd(*V.values());assert g;g=g if V[min(V)]>0 else -g
        for j in [f,l]:
            A={p:(v*u*g if j==f else v//g)for p,v in T[i][j].items()};assert j==f or all(v%g==0 for v in T[i][j].values())
            k=(j+1)%3;add(j,start if j==d else 0,start if k==d else 0,clip[i][j],clip[i][k],A)
        start+=clip[i][d]
    assert start==H[d];return H,O

def run():
    T,raw=transform();clip=[tuple(min(max(W[j][a]for a,b in u[j]),max(W[j][b]for a,b in u[(j-1)%3]))for j in range(3))for u in T];L={};seen=set();rows=0;h=hashlib.sha256();out=[];t=time.time()
    with gzip.open(A,'rb')as f:
      z=f.readline();h.update(z);assert z.decode().split()==['FMMQ1',*map(str,(*M,J['rank']))]
      for v in J['leaf_count']:
        G=v['group'];d=v['missing_axis'];assert not seen.intersection(G);seen.update(G);H,V=block_recipe(T,clip,G,d);assert list(H)==v['shape'];file,sha=v['source'];k=(H,file)
        if k not in L:L[k]=readpath(ROOT/file,H,sha)
        wt,Y=L[k];n=len(wt);assert n==v['nominal']
        for M0,X in zip(V,Y,strict=True):assert max(abs(int(X.min())),abs(int(X.max())))*sum(abs(v[-1])for v in M0)<1<<63
        cnt=0
        for i in range(0,n,40):
          k1=min(n,i+40);O=[]
          for j,S in enumerate(V):
              X=np.zeros((k1-i,M[j],M[(j+1)%3]),dtype=np.int64)
              for a,b,x,y,n0,n1,c in S:X[:,a:a+n0,b:b+n1]+=c*Y[j][i:k1,x:x+n0,y:y+n1]
              O.append(X.reshape((k1-i,-1)))
          for p in range(k1-i):
              ii=[np.flatnonzero(x[p]) for x in O]
              if any(len(z)==0 for z in ii):continue
              data=f.readline();assert data;h.update(data);w,V0=parse(data,M);r=1
              for x,j,(idx,val)in zip(O,ii,V0,strict=True):
                  assert np.array_equal(j,idx),(G,H,i+p)
                  q,rr=divmod(int(x[p,j[0]]),int(val[0]));assert rr==0 and max(-int(val.min()),int(val.max()))*abs(q)<1<<63
                  assert np.array_equal(x[p,j],val*q);r*=q
              assert w==wt[i+p]*r;rows+=1;cnt+=1
        assert cnt==v['active'];out.append(dict(group=G,exact_rows=cnt))
        print(G,H,rows,time.time()-t,flush=True)
      assert not f.readline()
    assert h.hexdigest()==J['sha256_uncompressed'] and seen==set(range(34)) and rows==J['rank']
    R=dict(shape=M,rank=rows,all_archive_rows_exact=rows,outer_Brent_slots=1600,distinct_pinned_leaf_archives=len(set(key[1]for key in L)),raw_Perminov_coefficient_SHA=raw,physical_archive_SHA=h.hexdigest(),groups=out,seconds=time.time()-t)
    (D/'audit_D88_public_46x84x57_exact_row_replay_result.json').write_text(json.dumps(R,indent=2)+'\n');print({k:v for k,v in R.items()if k!='groups'},flush=True)
if __name__=='__main__':run()
