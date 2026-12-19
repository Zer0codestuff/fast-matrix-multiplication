"""Dyadic butterfly GL4 gauges with all external basis work charged in signed SLPs."""
from pathlib import Path
from itertools import product
from functools import lru_cache
from fractions import Fraction as F
from math import lcm,gcd
from sympy import Matrix
import sys,time,json
from slp_tools import parse,prune,transpose,fmt,calc,info,tensor_ok
HERE=Path(__file__).resolve().parent
BASE=[parse(HERE/'sources'/f'201_{p}.slp',16,48)for p in ('L','R')]+[parse(HERE/'201-Pt.slp',16,48)]
I=tuple(tuple(F(i==j)for j in range(4))for i in range(4))
def sg(v):return 1 if next((x for x in v if x),0)>=0 else -1
@lru_cache(None)
def invt(A):return tuple(tuple(F(str(v))for v in R)for R in Matrix(A).inv().T.tolist())
def family():
 R={I:('identity',)}
 ws=[(F(1),F(1)),(F(1,2),F(1,2)),(F(1),F(1,2)),(F(1,2),F(1))]
 for Q in (((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))):
   for t,p in product(range(-1,len(ws)),repeat=2):
      if t==p==-1:continue
      A=[list(U)for U in I]
      for (i,j),k in zip(Q,(t,p),strict=True):
        if k<0:continue
        x,y=ws[k];A[i][i]=x;A[i][j]=y;A[j][i]=x;A[j][j]=-y
      R[tuple(map(tuple,A))]=(Q,t,p)
 return tuple(R.items())
@lru_cache(maxsize=4096)
def transform(t,R,C,order=0):
 D=BASE[t];N=16
 l0=lcm(*(x.denominator for v in R for x in v));l1=lcm(*(x.denominator for v in C for x in v));grid=2*l0*l1
 V=[tuple(grid*int(i==j)for j in range(N))for i in range(N)];Q=list(D['nodes'][:N]);ids={v:(i,1)for i,v in enumerate(V)}
 def emit(r,s=None,c=F(1)):
    i,di=r;A=V[i]
    if s is None:
       c=di*c
       if c in (-1,1):return i,int(c)
       a,b=c.numerator,c.denominator;Z=tuple(x*a//b for x in A);assert all(z*b==x*a for x,z in zip(A,Z,strict=True))
       e=1 if c>0 else -1;qn=('sca',i,abs(c))
    else:
       j,dj=s;B=V[j];e=1;Z=tuple(di*x+dj*y for x,y in zip(A,B,strict=True));qn=('add',(i,F(di)),(j,F(dj)))
    if not any(Z):return None,0
    d=sg(Z);Y=Z if d==1 else tuple(-z for z in Z)
    if Y in ids:j,f=ids[Y];return j,f*d
    j=len(Q);Q.append(qn);V.append(Z if e==1 else tuple(-z for z in Z));ids[Y]=j,d*e
    return j,e
 def add(r,s):
    if r[0]is None:return s
    if s[0]is None:return r
    return emit(r,s)
 def scaler(z,c):
    return z if c==1 or z[0]is None else emit(z,c=F(c))
 def move(idx,H,orient):
    B=[]
    for i,j in product(range(4),repeat=2):
      Z=[(idx[k*4+j if orient==0 else i*4+k],x)for k,x in enumerate(H[i if orient==0 else j])if x]
      sum0=(None,0)
      G={}
      for (a,b),c in Z:
        if c<0:c=-c;b=-b
        G.setdefault(c,[]).append((a,b))
      for c,W in G.items():
        u=(None,0)
        for t in W:u=add(u,t)
        sum0=add(sum0,scaler(u,c))
      B.append(sum0)
    return B
 idx=[(i,1)for i in range(N)]
 for p,A in ([(0,R),(1,C)]if order==0 else[(1,C),(0,R)]):
    if A!=I:idx=move(idx,A,p)
 for op,a,b in D['nodes'][N:]:
    if op=='sca':idx.append(scaler(idx[a],b))
    else:
      i,c=idx[a[0]];j,d=idx[b[0]];idx.append(add((i,c*a[1]),(j,d*b[1])))
 out=[(idx[i][0],F(idx[i][1])*s)for i,s in D['outputs']]
 assert all(i is not None for i,s in out)
 Z=prune(dict(nin=N,nodes=Q,outputs=out));return sum(info(Z).values()),Z
def best(t,R,C):
    z,Q=transform(t,R,C)
    v,W=transform(t,R,C,1)if R!=I and C!=I else(z,Q)
    return (v,W)if v<z else(z,Q)
def score(X,Y,Z):
    A=best(0,X,invt(Y));B=best(1,Y,invt(Z));C=best(2,invt(X),Z)
    v=[n for n,W in (A,B,C)];v[2]+=32
    return sum(v),v,[W for n,W in (A,B,C)]
def run(stage):
    t0=time.monotonic();G=family();best=[];H=dict(G);freq={}
    for i,(X,Z)in enumerate(product(H,H)):
        s,u,_=score(X,I,Z);best.append((s,u,X,I,Z));freq[s]=freq.get(s,0)+1
        if i%500==0:print(i,min(freq),round(time.monotonic()-t0,1),flush=True)
    if stage>=2:
        for _,_,X,Y,Z in sorted(best)[:32]:
          for Y in H:
             if Y==I:continue
             s,u,_=score(X,Y,Z);best.append((s,u,X,Y,Z));freq[s]=freq.get(s,0)+1
    best.sort();R=[]
    for i,(s,u,X,Y,Z)in enumerate(best[:20]):
        r,z,Q=score(X,Y,Z);assert r==s and z==u
        A,B,P=Q;C=transpose(P);assert tensor_ok(calc(A)[1],calc(B)[1],calc(C)[1])==[0,0,0]
        stem=f'DPS48-BUTTERFLY-{stage}-{i}';n=dict(linear=s,slot_costs=u,bases=[H[X],H[Y],H[Z]],stem=stem)
        if i<8 or s<=200:
            for k,T in zip(('L','R','Pt','P'),(A,B,P,C),strict=True):(HERE/f'{stem}-{k}.slp').write_text(fmt(T))
        R.append(n)
    Out=dict(stage=stage,axis_bases=len(G),checked=len(best),best=R,secs=time.monotonic()-t0,scope='dyadic two-by-two butterfly blocks on outer axes; beam expansion to inner; standard basis and signed evaluation, all top20 exact')
    (HERE/f'DPS48-BUTTERFLY-PILOT-stage{stage}.json').write_text(json.dumps(Out,indent=2)+'\n');print({k:v if k!='best'else v[:6]for k,v in Out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 1)
