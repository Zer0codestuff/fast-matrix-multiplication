"""Koszul rank on the actual coupled packet instead of equal-slice restriction."""
import argparse,collections,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint
p=argparse.ArgumentParser();p.add_argument('source',type=int);p.add_argument('--h',type=int,default=5)
p.add_argument('--seconds',type=int,default=55);p.add_argument('--max-d',type=int,default=7)
p.add_argument('--trials',type=int,default=3);a=p.parse_args()
F=json.load(open(f'FMM-A892-quad-common-seed{a.source}-local-model.json'))['template']
G=json.load(open(f'FMM-A894-tensor-power-koszul-packets-source{a.source}-h{a.h}.json'))
F=[[[Q(x)for x in v]for v in F[k]]for k in 'uvw']
P=101;rng=random.Random(59998342);nd=np.random.default_rng(59998342)
def mod(x):return x.numerator*pow(x.denominator,-1,P)%P
def compact(t,J):
    R=flint.fmpq_mat([[str(z)for z in F[t][j]]for j in J])
    B,r=R.rref();L=[next(j for j in range(R.ncols())if B[i,j])for i in range(r)]
    return np.array([[mod(F[t][i][l])for l in L]for i in J],dtype=np.int64)
def pack(A):
    du,dv,dw=[m.shape[1] for m in A];N=A[0].shape[0]
    X=[np.zeros((4*N,d),dtype=np.int64)for d in [4*du,3*dv,4*dw]]
    for j in range(4):
        jj=slice(j*N,(j+1)*N)
        X[0][jj,j*du:(j+1)*du]=A[0]
        X[2][jj,j*dw:(j+1)*dw]=A[2]
        if j<3:X[1][jj,j*dv:(j+1)*dv]=A[1]
        else:
            for i,s in enumerate([1,-1,-1]):X[1][jj,i*dv:(i+1)*dv]=s*A[1]
    return X
def shape(d,w):
    U=list(itertools.combinations(range(d),w));V=list(itertools.combinations(range(d),w+1))
    I={v:i for i,v in enumerate(V)}
    R=[(I[tuple(sorted(S+(j,)))],i,j,(-1)**sum(k<j for k in S))for i,S in enumerate(U)for j in range(d)if j not in S]
    return len(U),len(V),R
shapes={}
for d in range(3,a.max_d+1):
    for w in range(1,d-1):shapes[d,w]=shape(d,w)
def kosz(A,axis,Z,d,w):
    B,C=[A[i]for i in range(3)if i!=axis];V=A[axis]@Z.T
    du,dw=B.shape[1],C.shape[1];f,g,E=shapes[d,w]
    M=np.zeros((g*du,f*dw),dtype=np.int64)
    S=np.einsum('pi,pj,pk->ijk',B,C,V,optimize=True)%P
    for x,y,i,s in E:M[x*du:(x+1)*du,y*dw:(y+1)*dw]=s*S[:,:,i]
    return flint.nmod_mat((M%P).tolist(),P).rank()
t0=time.monotonic();out=[]
for I in G:
    if I['closed']or I['h']!=a.h:continue
    if time.monotonic()-t0>=a.seconds:break
    J=I['slots'];R=[compact(k,J)for k in range(3)];A=pack(R);dims=[m.shape[1]for m in A]
    h=a.h;best=None;hit=False
    for d in [3,5,7,4,6,8,9]:
        if d>a.max_d:continue
        for axis in sorted(range(3),key=lambda q:-dims[q]):
            if d>dims[axis]:continue
            u,v=[dims[k]for k in range(3)if k!=axis]
            for w in sorted(range(1,d-1),key=lambda w:abs(2*w+1-d)):
                f,g,_=shapes[d,w];b=math.comb(d-1,w)
                if min(u*g,v*f)<=(4*h-1)*b: continue
                for it in range(a.trials):
                    Z=nd.integers(-2,3,size=(d,dims[axis]));r=kosz(A,axis,Z,d,w)
                    if best is None or r*best[1]>best[0]*b:best=(r,b,axis,d,w,Z.tolist())
                    if r>(4*h-1)*b:hit=True;break
                if hit:break
            if hit:break
        if hit:break
    print(J,I['linear'],'closed',hit,'best',best[:5]if best else None,flush=True)
    out.append(dict(h=h,slots=J,linear=I['linear'],best=best,closed=hit))
with Path(f'FMM-A895-tied-packet-koszul-source{a.source}-h{a.h}-d{a.max_d}.json').open('x')as f:
    json.dump(out,f,separators=(',',':'));f.write('\n')
print('TOTAL',len(out),sum(x['closed']for x in out),round(time.monotonic()-t0,3))
