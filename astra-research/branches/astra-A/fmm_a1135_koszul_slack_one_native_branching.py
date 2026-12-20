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
F0=[];data=[];physical=[]
for c in E['cuts']:
    g=dict(zip(c['J'],c['y']));f=B*sp.Matrix([g.get(j,0)for j in piv]);F0.append(f)
    Y=U.T*sp.diag(*(V*f))*W;physical.append(Y);data.append(Y*E0.T)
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
rec=[];U0=[];W0=[];dims=[d0,d1];hist=[];branches=[];native=[j for j in range(n)if m[j]];descent={}
Nat0={j:read(H['spaces'][str(j)][0])for j in native};Nat1={j:st((E0*read(H['spaces'][str(j)][1])).columnspace(),Dw)for j in native}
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
    def clean(M,d):
        v=mod(M);G,r=flint.nmod_mat(v.tolist(),103).rref()
        return np.array(G.tolist(),dtype=np.int64)[:r]
    U=clean(E1,d0);W=clean(E2,d1)
    # Full/modal saturation of the unprojected tensor can force an orientation.
    fullL=rk(mod(sp.Matrix.hstack(*[physical[t]for t in J])))
    fullR=rk(mod(sp.Matrix.hstack(*[physical[t].T for t in J])))
    projL=rk(mod(sp.Matrix.hstack(*[data[t]for t in J])))
    projR=rk(mod(sp.Matrix.hstack(*[data[t].T for t in J])))
    # When one side has full concatenated rank, the other equals the actual
    # Koszul image rank and supports all its term images. If both known full
    # the actual Koszul rank is saturated, and both are valid.
    full_left=(fullL>=cap+1 or projL>=cap)
    full_right=(fullR>=cap+1 or projR>=cap)
    X0=sp.Matrix.vstack(*[F0[j].T for j in J])
    extraL={};extraR={}
    for j in p['sup']:
        if not m[j]:continue
        f=X0*L[j,:].T
        a1=[]
        for a0 in range(3):
            cols=[]
            for i0,j0 in S:
                c=f[j0] if i0==a0 else -f[i0] if j0==a0 else 0
                cols.append(c*Nat0[j])
            a1.append(L0*sp.Matrix.vstack(*cols))
        a2=[]
        for i0,j0 in S:
            cols=[]
            for a0 in range(3):
                c=f[j0] if i0==a0 else -f[i0] if j0==a0 else 0
                cols.append(c*Nat1[j])
            a2.append(R0*sp.Matrix.vstack(*cols))
        extraL[j]=clean(sp.Matrix.vstack(*a1),Nat0[j].cols)
        extraR[j]=clean(sp.Matrix.vstack(*a2),Nat1[j].cols)
    opts=([0,1] if r==2*cap or (full_left and full_right)else [0]if full_right else [1]if full_left else [0,1])
    rec.append(dict(index=i,J=J,cap=cap,rank=r,left_rank=U.shape[0],right_rank=W.shape[0],
                    full_paired_left=full_left,full_paired_right=full_right,opts=opts,all_saturated=r==2*cap or (full_left and full_right)))
    branches.append((i,U,W,extraL,extraR,opts,r==2*cap or (full_left and full_right)))
def step(A,B):return clean(np.vstack([A,B]),A.shape[1]) if False else clean(sp.Matrix(np.vstack([A,B]).tolist()),A.shape[1])
def faststep(A,B):
    if not B.shape[0]:return A
    Z=np.vstack([A,B]);G,r=flint.nmod_mat(Z.tolist(),103).rref()
    return np.array(G.tolist(),dtype=np.int64)[:r]
def key(A,B):return (bytes(A.astype(np.uint8)),bytes(B.astype(np.uint8)))
def native_key(U,W):
    return tuple(bytes(U[j].astype(np.uint8))for j in native)+tuple(bytes(W[j].astype(np.uint8))for j in native)
def as_key(U,W,L,R):return (key(U,W),native_key(L,R))
# Forced/exact panels first, then those with strongest individual native constraints.
branches.sort(key=lambda t:(not t[6],len(t[5]),-(sum(v.shape[0]for v in t[3].values())+sum(v.shape[0]for v in t[4].values())),t[0]))
A0=np.empty((0,d0),dtype=np.int64);B0=np.empty((0,d1),dtype=np.int64)
L0={j:np.empty((0,Nat0[j].cols),dtype=np.int64)for j in native};R0={j:np.empty((0,Nat1[j].cols),dtype=np.int64)for j in native}
D={as_key(A0,B0,L0,R0):(A0,B0,L0,R0,[])};H0=[];ready=True;clock=time.monotonic()+80
for i,A,B,ExtL,ExtR,opts,exact in branches:
    if time.monotonic()>clock:ready=False;break
    P={};killed=collections.Counter()
    for U,W,L,R,T in D.values():
      for sides in ([tuple(opts)] if exact else [(x,)for x in opts]):
        X,Y,LL,RR=U,W,L.copy(),R.copy();bad=False
        for s in sides:
          if s==0:
            X=faststep(X,A);J0=ExtL;K0=LL
            if d0-X.shape[0]<3:
                killed['left_paired']+=1;bad=True;break
          else:
            Y=faststep(Y,B);J0=ExtR;K0=RR
            if d1-Y.shape[0]<3:
                killed['right_paired']+=1;bad=True;break
          for j,Z in J0.items():
            K0[j]=faststep(K0[j],Z)
            if K0[j].shape[1]-K0[j].shape[0]<m[j]:
                killed['native_'+str(s)]+=1;bad=True;break
          if bad:break
        if not bad:P.setdefault(as_key(X,Y,LL,RR),(X,Y,LL,RR,T+[[i,list(sides)]]))
      if len(P)>18000 or time.monotonic()>clock:ready=False;break
    H0.append(dict(index=i,states_before=len(D),remaining=len(P),excluded=dict(killed)))
    D=P
    if not D or not ready:break
best=sorted(((d0-U.shape[0],d1-V.shape[0],T,U.tolist(),V.tolist(),
              {j:[L[j].shape[1]-L[j].shape[0],R[j].shape[1]-R[j].shape[0]]for j in native})for U,V,L,R,T in D.values()),
            key=lambda z:(z[0]+z[1],z[0],z[2]))[:3]
out=dict(helpers=h,profile=m,initial_dimensions=[d0,d1],possibly_invisible_count=3,
         near_saturated_koszul=rec,binary_clauses=len(branches),cover=H0,complete=ready,
         states_remaining=len(D),best_states=best)
with Path('FMM-A1135-four-exterior-slack-one-native-branches.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write(chr(10))
print({k:v for k,v in out.items()if k not in ('near_saturated_koszul','best_states')},[z[:2]for z in best],flush=True)
