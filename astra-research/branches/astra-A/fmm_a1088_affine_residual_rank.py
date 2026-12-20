"""Subtract four certified coefficient lifts; test the genuine shared affine residual."""
import argparse,collections,itertools,json,math,random,time
from pathlib import Path
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',required=True);p.add_argument('--middle',type=int,default=650);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
Z=json.load(open('FMM-A1087-independent-four-dyad-affines.json'))
E=next(z for z in json.load(open('FMM-A1069-second-two-invisible-subcharts.json'))if z['subchart']==0)
P=json.load(open('FMM-A1078-visible-scalar-feedback-base.json'))
D=next(x for x in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))if x['helpers']==E['helpers'])
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in q]for q in M.tolist()]
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def prim(s):
    d=math.lcm(*(int(sp.denom(x))for x in s));w=[int(x*d)for x in s];g=math.gcd(*w)
    return tuple(x//(g if next(x for x in w if x)>0 else -g)for x in w)
def norm(A):
    return sp.Matrix([prim(r)for r in A.tolist() if any(r)])
def mod(X,q=103):
    return np.array([[int(sp.numer(x))*pow(int(sp.denom(x))%q,-1,q)%q for x in row]for row in X.tolist()],dtype=np.int64)
def rk(Z,q=103):
    return flint.nmod_mat((Z%q).tolist(),q).rank()
L=sp.Matrix(D['lines']);n=L.rows;h=E['helpers'];m=E['profile']
U,V,W=[sp.Matrix([F[k][i]for i in I+h])for k in 'uvw'];U,V,W=[B[:,list(B.rref()[1])]for B in (U,V,W)];d=V.cols
G={int(j):list(map(read,M))for j,M in P['final'].items()}
G[n]=list(map(read,E['external_bases'][0]));C={int(j):q for j,q in Z['fixed'].items()}
u,v,w=U,V,W
for j,R in C.items():
    u=u.col_join(-G[j][0].T);v=v.col_join(read(R['offset']).T);w=w.col_join(G[j][2].T)
    if R['free']==0:del G[j]
    else:G[j][1]=read(R['kernel'])
cap={j:m[j]if j<n else 1 for j in G}
print('RESIDUAL',sum(cap.values()),[(j,[B.cols for B in G[j]])for j in G if j>=n],flush=True)
X=list(map(mod,(u,v,w)));states=collections.Counter()
def proj(k):
    z=(u,v,w)[k].cols
    out={tuple(tuple(j)for j in sp.eye(z).tolist()):sp.eye(z)}
    C0=[A[k]for j,A in G.items()if A[k].cols<=5]
    for q in (1,2):
        for j in itertools.combinations(C0,q):
            A=st(j,z);T=st(A.T.nullspace(),z).T
            if T.rows:
                R=norm(T);out[tuple(tuple(v)for v in R.tolist())]=R
    return list(out.values())
A,B=proj(0),proj(2);order=[]
for M,N in itertools.product(A,B):
    J=[j for j,T in G.items()if any(M*T[0])and any(N*T[2])]
    order.append((sum(cap[j]for j in J),-M.rows*N.rows,J,M,N))
order.sort(key=lambda t:(t[0],t[1]))
h0=list(L.T.rref()[1]);L0=L[h0,:].inv()
rows=set();axes=[]
def add(w):
    if any(w):rows.add(prim(w))
for p0 in D['cuts']:
    g=dict(zip(p0['J'],p0['y']));f=L0*sp.Matrix([g.get(k,0)for k in h0]);add(f)
comp=[G[j][1] for j in G if j>=n]
for k in (3,2,1):
    for J in itertools.combinations(comp,k):
        A=st(J,d)
        Q=st(A.T.nullspace(),d)
        if not Q.cols:continue
        qq=L*Q
        for g in Q.columnspace():add(g)
        for s in range(1,min(Q.cols,4)):
            for J0 in itertools.combinations([j for j in range(n)if j in G and any(qq[j,:])],s):
                R=qq[list(J0),:]
                if R.rank()!=s:continue
                for c in R.nullspace()[:1]:add(Q*c)
pool=list(rows);pool.sort(key=lambda f:(sum(cap[j]for j,T in G.items()if any(sp.Matrix(1,d,f)*T[1])),sum(abs(x)for x in f),f))
# For small middle contracts and near-rank bound, include a Koszul map on 3 slices.
P0=[]
for k in (1,2,3):
    cap1={1:min(180,len(pool)),2:min(48,len(pool)),3:min(23,len(pool))}[k]
    for J in itertools.combinations(range(cap1),k):
        A=sp.Matrix([pool[j]for j in J]);k0=mod(A)
        if rk(k0)!=k:continue
        S=[j for j,T in G.items()if any(A*T[1])]
        P0.append((sum(cap[j]for j in S),k,J,S,A,k0@X[1].T%103))
P0.sort(key=lambda z:(z[0],z[1],z[2]))
proof=None
for _,__,J,A,B in order[:100]:
    if time.monotonic()>deadline:break
    Y=mod(A)@X[0].T%103;Z0=mod(B)@X[2].T%103;states['axial_quotients']+=1
    for _,k,__ ,S,M,T in P0[:a.middle]:
        if time.monotonic()>deadline:break
        S=[j for j in S if j in J]
        b=sum(cap[j]for j in S)
        if not b:continue
        Q=np.einsum('ip,jp,kp->ijk',Y,T,Z0,optimize=True)%103
        ranks=[rk(np.moveaxis(Q,j,0).reshape(Q.shape[j],-1))for j in range(3)]
        states['projections']+=1
        if max(ranks)>b:
            proof=dict(kind='flattening',projectors=list(map(write,[A,M,B])),active=S,rank_lower=max(ranks),cap=b);break
        if k==3 and max(ranks)>=b-2:
            C0=np.zeros((A.rows*3,B.rows*3),dtype=np.int64)
            for i,j in itertools.combinations(range(3),2):
                k0=3-i-j
                C0[B.rows*0:B.rows*0,:] # keep actual block shape explicit below
                C0[A.rows*i:A.rows*(i+1),B.rows*j:B.rows*(j+1)]=Q[:,k0,:]
                C0[A.rows*j:A.rows*(j+1),B.rows*i:B.rows*(i+1)]=-Q[:,k0,:]
            r=rk(C0);states['Koszul']+=1
            if r>2*b:
                proof=dict(kind='Koszul',projectors=list(map(write,[A,M,B])),active=S,rank_lower=r,cap=2*b);break
    if proof:break
out=dict(helpers=h,profile=m,subchart=0,result=proof,counts=dict(states),dimension_budget=sum(cap.values()),middle_bank=len(P0))
with Path(f'FMM-A1088-affine-residual-rank-{a.tag}.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
print(out,flush=True)
