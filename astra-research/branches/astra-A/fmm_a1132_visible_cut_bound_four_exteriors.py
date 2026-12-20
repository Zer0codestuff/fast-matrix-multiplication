"""Use the very same visible W-line to measure rank cost of the unseen products."""
import json,itertools,math
from pathlib import Path
import numpy as np
import flint,sympy as sp
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json')); I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
Z=json.load(open('FMM-A1128-four-exterior-witness-quotients-offset1.json'))[0];h=Z['helpers'];m=Z['profile'];raw=I+h
E=next(z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))if z['helpers']==h)
C=next(z for z in json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset0.json'))if z['helpers']==h)
L=sp.Matrix(E['lines']);n=L.rows
U,V,W=[sp.Matrix([F[k][i]for i in raw])for k in 'uvw'];U,V,W=[B[:,list(B.rref()[1])]for B in (U,V,W)]
piv=list(L.T.rref()[1]);B=L[piv,:].inv()
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
A0,B0=map(read,Z['physical_uw_spaces']);assert A0.cols==B0.cols==1
E0=sp.Matrix.hstack(*B0.T.nullspace()).T
data=[];V0=[]
for c in E['cuts']:
    g=dict(zip(c['J'],c['y']));f=B*sp.Matrix([g.get(j,0)for j in piv]);V0.append(f)
    data.append(U.T*sp.diag(*(V*f))*W*E0.T)
def wedge(A,p):
    d,b,c=A.shape
    L=list(itertools.combinations(range(d),p));M=list(itertools.combinations(range(d),p+1));S={g:i for i,g in enumerate(M)}
    X=np.zeros((len(M)*b,len(L)*c),dtype=np.int64)
    for i,j in enumerate(L):
      for t in range(d):
        if t in j:continue
        u=S[tuple(sorted((*j,t)))];v=-1 if sum(q<t for q in j)&1 else 1
        X[u*b:(u+1)*b,i*c:(i+1)*c]=v*A[t]
    return X
def mod(M):
    return np.array([[int(sp.numer(x))*pow(int(sp.denom(x))%103,-1,103)%103 for x in row]for row in M.tolist()],dtype=np.int64)
def rankm(X):return flint.nmod_mat((X%103).tolist(),103).rank()
P=list(map(mod,data));best=None;sat={}
for z in C['cuts']:
    J=z['J'];n0=sum(m[j]for j in z['sup']);A=np.array([P[j]for j in J]);r=[]
    for i in range(3):r.append((rankm(np.moveaxis(A,i,0).reshape(A.shape[i],-1)),f'flatten{i}'))
    if len(J)>=3:
        p=(len(J)-1)//2;X=wedge(A,p);q=math.comb(len(J)-1,p);r.append(((rankm(X)+q-1)//q,f'Koszul{p}'))
    r,typ=max(r);b=r-n0
    note=dict(panel=J,measured_rank=r,native_paid=n0,needed_invisible=b,method=typ)
    if best is None or b>best['needed_invisible']:best=note
    if b>=2:
        sat.setdefault(b,[]).append(note)
assert best
# With U-independence in a saturated true panel, the quotient rank-one
# rowspace forces all visible W-factors onto exactly this single line.
assert '0'in Z['independent_outside_axes']
out=dict(helpers=h,profile=m,exteriors=4,visible_max=4-best['needed_invisible'],best=best,
         projected_right=write(E0),counts={k:len(v)for k,v in sat.items()})
with Path('FMM-A1132-four-exterior-visible-upper.json').open('x')as file:json.dump(out,file,indent=2);file.write(chr(10))
print(out,flush=True)
