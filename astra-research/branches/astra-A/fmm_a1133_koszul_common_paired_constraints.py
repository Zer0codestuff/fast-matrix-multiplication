"""Constrain the same three unseen physical dyads via saturated projected Koszul maps."""
import collections,itertools,json,math
from pathlib import Path
import numpy as np
import flint,sympy as sp
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json')); I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
Z=json.load(open('FMM-A1128-four-exterior-witness-quotients-offset1.json'))[0];h=Z['helpers'];m=Z['profile'];raw=I+h
H=json.load(open('FMM-A1124-four-exterior-relaxation-base.json'))['witness'];assert H['profile']==m
R=json.load(open('FMM-A1132-four-exterior-visible-upper.json'));assert R['visible_max']==1
E=next(z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))if z['helpers']==h)
C=next(z for z in json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset0.json'))if z['helpers']==h)
L=sp.Matrix(E['lines']);n=L.rows;d=L.cols
U,V,W=[sp.Matrix([F[k][i]for i in raw])for k in 'uvw'];U,V,W=[B[:,list(B.rref()[1])]for B in (U,V,W)]
piv=list(L.T.rref()[1]);B=L[piv,:].inv()
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def mod(M):
    return np.array([[int(sp.numer(x))*pow(int(sp.denom(x))%103,-1,103)%103 for x in row]for row in M.tolist()],dtype=np.int64)
def rk(Z):return flint.nmod_mat((Z%103).tolist(),103).rank()
def fath(M):
    D=math.lcm(*(int(sp.denom(x))for x in M));B=flint.fmpz_mat([[int(D*x)for x in r]for r in M.tolist()])
    Q,n=B.nullspace()
    return sp.Matrix([[int(Q[i,j])for i in range(Q.nrows())]for j in range(n)])if n else sp.zeros(0,M.cols)
E0=read(R['projected_right']);G=read(H['spaces'][str(n)][0])
K=st(sp.Matrix([L[j,:].tolist()[0]for j in range(n)if m[j]]).T.columnspace(),d)
assert G.cols==5 and K.cols==11
F0=[];data=[]
for c in E['cuts']:
    g=dict(zip(c['J'],c['y']));f=B*sp.Matrix([g.get(j,0)for j in piv]);F0.append(f)
    data.append(U.T*sp.diag(*(V*f))*W*E0.T)
Du,Dw=U.cols,E0.rows;d0=G.cols*K.cols;d1=Dw*K.cols
def wedge(Z):
    d=len(Z);b,c=Z[0].shape
    RR=list(itertools.combinations(range(d),2));J={v:i for i,v in enumerate(RR)}
    X=sp.zeros(len(RR)*b,d*c)
    for i in range(d):
      for t in range(d):
        if t==i:continue
        j=J[tuple(sorted((i,t)))];v=-1 if i<t else 1
        X[j*b:(j+1)*b,i*c:(i+1)*c]=v*Z[t]
    return X,RR
rec=[];U0=[];W0=[];dims=[d0,d1];hist=[]
for i,p in enumerate(C['cuts']):
    J=p['J'];n0=sum(m[j]for j in p['sup']);cap=n0+3
    if len(J)!=3:continue
    M,S=wedge([data[j]for j in J]);r=rk(mod(M))
    if r>2*cap:
        rec.append(dict(index=i,J=J,cap=cap,rank=r,reason='direct-contradiction'));break
    if r!=2*cap:continue
    L0,R0=fath(M.T),fath(M)
    F=sp.Matrix.vstack(*[F0[j].T for j in J])*K
    A1=[];B1=[]
    # Image generator for one rank-one term, parametrized bilinearly by u and v.
    for a0 in range(3):
        cols=[]
        for i0,j0 in S:
            f0=F[j0,:] if i0==a0 else -F[i0,:] if j0==a0 else sp.zeros(1,K.cols)
            cols.append(sp.kronecker_product(G,f0))
        A1.append(L0*sp.Matrix.vstack(*cols))
    # Row-space generator from any wedge coordinate: v has the same unknown K coordinates.
    for i0,j0 in S:
        cols=[]
        for a0 in range(3):
            f0=F[j0,:] if i0==a0 else -F[i0,:] if j0==a0 else sp.zeros(1,K.cols)
            cols.append(sp.kronecker_product(sp.eye(Dw),f0))
        B1.append(R0*sp.Matrix.vstack(*cols))
    E1=sp.Matrix.vstack(*A1);E2=sp.Matrix.vstack(*B1)
    U0.extend(E1.tolist());W0.extend(E2.tolist())
    A0=sp.Matrix(U0);B0=sp.Matrix(W0)
    k=[d0-rk(mod(A0)),d1-rk(mod(B0))]
    if k!=dims:
        hist.append(dict(index=i,J=J,cap=cap,rank=r,left_upper=k[0],right_upper=k[1]))
        dims=k
    rec.append(dict(index=i,J=J,cap=cap,rank=r,reason='saturated'))
    if min(dims)<3:break
out=dict(helpers=h,profile=m,initial_dimensions=[d0,d1],possibly_invisible_count=3,common_dyad_dimension_upper=dims,
         changes=hist,saturated_koszul=rec)
if U0:out['left_constraints']=write(sp.Matrix(U0).rref()[0])
if W0:out['right_constraints']=write(sp.Matrix(W0).rref()[0])
with Path('FMM-A1133-four-exterior-common-paired-constraints.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write(chr(10))
print({k:v for k,v in out.items()if k not in ('left_constraints','right_constraints')},flush=True)
