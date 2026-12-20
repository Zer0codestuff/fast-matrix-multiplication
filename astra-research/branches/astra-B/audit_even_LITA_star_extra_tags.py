"""Classify exact physical star-mask term drops by native coefficient family."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import Counter
from fractions import Fraction as F
import gzip,sys,json,time
from flint import fmpq_mat
from sympy import Matrix
from install_E51_column_aggregate import load,read


def tags(d):
 for U in combinations(range(d+1),3):
    for i,j,k in permutations(U):
        for b in (0,3):
            if i<j<k or i>j>k:yield ('cube',(i,j,k),b)
            yield ('tri',(i,j,k),b)
 for i,j in combinations(range(d),2):
    for a,b in ((i,j),(j,i)):
        for t in range(4):
            if (a,b)==(0,1)and t in (1,3):continue
            for u in range(3):yield ('edge',(a,b),3*t+u)
 for i,j in product(range(d),range(26)):yield ('boundary',(i,),j)
 for j in range(10):yield ('center',(),j)


def audit(cert):
 p=Path(cert);J=json.loads(p.read_text());n=J['shape'][0];d=n//2;M=[set(J[k+'_holes'])for k in 'ABC'];R=[{i//n for i in Z}for Z in M];C=[{i%n for i in Z}for Z in M];G=[Matrix(J0).applyfunc(F)for J0 in J['gauge']];L=[g.inv().T for g in G]
 def mat(V):return fmpq_mat([[str(z)for z in W]for W in V.tolist()]);
 P=[mat(G[i][:,sorted(set(range(n))-R[i])].T)for i in range(3)];Q=[mat(L[(i+1)%3][:,sorted(set(range(n))-C[i])])for i in range(3)];D=[[],[],[]];t0=time.monotonic()
 with gzip.open(J['source'],'rt')as f:
    S,r=load(f);assert S==(n,n,n)
    for i,((w,V),tag) in enumerate(zip(map(read,f),tags(d),strict=True)):
        for k,W in enumerate(V):
            X=dict(W);A=fmpq_mat([[X.get(i*n+j,0)for j in range(n)]for i in range(n)])
            if not any((P[k]*A).entries()) and not any((A*Q[k]).entries()):D[k].append((i,tag))
 assert list(map(len,D))==J['phase_omissions'];assert len({i for x in D for i,_ in x})==J['union'];C=[dict(Counter(t[0]+':'+str(t[2])for _,t in W))for W in D];K=dict(physical_cert=p.name,counts=C,dropped=D,seconds=time.monotonic()-t0);p.with_name(p.name.removesuffix('-certificate.json')+'-exact-drop-tags.json').write_text(json.dumps(K,indent=2)+'\n');print({k:v for k,v in K.items()if k!='dropped'},flush=True)
if __name__=='__main__':audit(sys.argv[1])
