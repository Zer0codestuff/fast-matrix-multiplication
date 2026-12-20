"""Constrain the same three unseen physical dyads via saturated projected Koszul maps."""
import collections,itertools,json,math,time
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
rec=[];U0=[];W0=[];dims=[d0,d1];hist=[];branches=[];ALLU=sp.zeros(0,d0);ALLW=sp.zeros(0,d1)
for i,p in enumerate(C['cuts']):
    J=p['J'];n0=sum(m[j]for j in p['sup']);cap=n0+3
    if len(J)!=3:continue
    M,S=wedge([data[j]for j in J]);r=rk(mod(M))
    if r>2*cap:
        rec.append(dict(index=i,J=J,cap=cap,rank=r,reason='direct-contradiction'));break
    if r<2*cap-1:continue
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
    for k0,M0 in enumerate((E1,E2)):
        A0=(ALLU,ALLW)[k0].col_join(M0).rref()[0];A0=A0[[i for i in range(A0.rows)if any(A0[i,:])],:]
        if k0==0:ALLU=A0
        else:ALLW=A0
    def clean(M,d):
        v=mod(M);G,r=flint.nmod_mat(v.tolist(),103).rref()
        return np.array(G.tolist(),dtype=np.int64)[:r]
    U=clean(E1,d0);W=clean(E2,d1)
    rec.append(dict(index=i,J=J,cap=cap,rank=r,left_rank=U.shape[0],right_rank=W.shape[0]))
    if r==2*cap:
        U0.extend(U.tolist());W0.extend(W.tolist())
    else:
        branches.append((i,U,W))
# Every branch's equations are a subset of these exact maximal row spaces.
rng=__import__('random').Random(277173)
print('MAXIMAL_EXACT_RANKS',ALLU.rows,ALLW.rows,'dimensions',d0-ALLU.rows,d1-ALLW.rows,flush=True)
seq=[]
for i in range(K.cols):seq.append(tuple(int(x)for x in sp.eye(K.cols)[:,i]))
for i,j in itertools.combinations(range(K.cols),2):
    for k in (-2,-1,1,2):seq.append(tuple(int(x)for x in sp.eye(K.cols)[:,i]+k*sp.eye(K.cols)[:,j]))
for _ in range(600):
    J=rng.sample(range(K.cols),3);seq.append(tuple(int(x)for x in sum((rng.choice((-1,1))*sp.eye(K.cols)[:,j]for j in J),sp.zeros(K.cols,1))))
hits=[];tested=0;dims0=collections.Counter();best=[]
Vq=read(Z['physical_uw_spaces'][0])
U0=G.gauss_jordan_solve(Vq)[0]
for z in dict.fromkeys(seq):
    v=sp.Matrix(z);w=K*v
    if any(w.row_join(L[j,:].T).rank()==1 for j in range(n)):continue
    M=ALLU*sp.kronecker_product(sp.eye(G.cols),v)
    N=ALLW*sp.kronecker_product(sp.eye(Dw),v)
    tested+=1
    r0=rk(mod(M));r1=rk(mod(N));dims0[(G.cols-r0,Dw-r1)]+=1
    if r0==G.cols or r1==Dw:continue
    M0=st(M.nullspace(),M.cols);N0=st(N.nullspace(),N.cols)
    if M0.cols and N0.cols:hits.append((v,M0,N0))
    if len(hits)>=35:break
for zz in itertools.combinations(hits,3):
    U=U0;V0=sp.zeros(Dw*K.cols,0);rec0=[]
    for v,M,N in zz:
        q0=next((x for x in M.columnspace()if U.row_join(x).rank()>U.cols),None)
        if q0 is None:break
        q1=next((x for x in N.columnspace()if V0.row_join(sp.kronecker_product(x,v)).rank()>V0.cols),None)
        if q1 is None:break
        U=U.row_join(q0);V0=V0.row_join(sp.kronecker_product(q1,v))
        rec0.append(dict(middle=write(v),left=write(q0),right_after_visible_kill=write(q1)))
    if len(rec0)==3:best=rec0;break
out=dict(helpers=h,profile=m,koszul_panels=len(rec),maximal_left_dimension=d0-ALLU.rows,maximal_right_dimension=d1-ALLW.rows,
         middle_points_tested=tested,exact_rankone_middle_points=len(hits),explicit_shared_middle_witness=best,
         exact_rows_left=write(ALLU),exact_rows_right=write(ALLW),parameter_axes=list(map(write,[G,K,E0])),
         quotient_visible_left=write(U0))
with Path('FMM-A1141-maximal-four-exterior-paired-relaxation.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write(chr(10))
print({k:v for k,v in out.items()if k not in ('exact_rows_left','exact_rows_right','parameter_axes')},flush=True)
